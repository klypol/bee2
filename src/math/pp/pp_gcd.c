/*
*******************************************************************************
\file pp_gcd.c
\brief Binary polynomials: Euclidian gcd algorithms
\project bee2 [cryptographic library]
\created 2012.03.01
\version 2025.09.14
\copyright The Bee2 authors
\license Licensed under the Apache License, Version 2.0 (see LICENSE.txt).
*******************************************************************************
*/

#include "bee2/core/util.h"
#include "bee2/math/ww.h"

/*
*******************************************************************************
Алгоритм Евклида

В функциях ppGCD(), ppExGCD() реализованы бинарные алгоритмы,
не требующие прямых делений.

В функции ppExGCD() пересчитываются многочлены da, db, da0, db0
такие, что
	da0 * aa + db0 * bb = u,
	da * aa + db * bb = v,
где aa = a / x^s, bb = b / x^s, s -- max целое т.ч. x^s | a и x^s | b.
Многочлены u и v поддерживают вычисление \gcd(aa, bb). Если u >= v, то u
заменяется на u + v, а если u < v, то v заменяется на v + u.
Как только u == 0 вычисления останавливаются и возвращается тройка
	(2^s * v, da, db).
В функции ppExGCD() реализован алгоритм:
	u <- aa
	da0 <- 1, db0 <- 0
	v <- bb
	da <- 0, db <- 1
	пока (u != 0)
	{
		пока (u делится на x)
			u <- u / x
			если (da0 и db0 делятся на x)
				da0 <- da0 / x, db0 <- db0 / x
			иначе
				da0 <- (da0 + bb) / x, db0 <- (db0 + aa) / x
		пока (v делится на x)
			v <- v / x
			если (da и db делятся на x)
				da <- da / x, db <- db / x
			иначе
				da <- (da + bb) / x, db <- (db + aa) / x
		если (u >= v)
			u <- u + v
			da0 <- da0 + da, db0 <- db0 + db
		иначе // u < v
			v <- v + u
			da <- da + da0, db <- db + db0
	}
*******************************************************************************
*/

#define ppGCD_local(n, m)\
/* u */		O_OF_W(n),\
/* v */		O_OF_W(m)

void ppGCD(word d[], const word a[], size_t n, const word b[], size_t m,
	void* stack)
{
	register size_t s;
	word* u;			/* [n] */
	word* v;			/* [m] */
	// pre
	ASSERT(wwIsDisjoint2(a, n, d, MIN2(n, m)));
	ASSERT(wwIsDisjoint2(b, m, d, MIN2(n, m)));
	ASSERT(!wwIsZero(a, n) && !wwIsZero(b, m));
	// разметить стек
	memSlice(stack,
		ppGCD_local(n, m), SIZE_MAX,
		&u, &v);
	// d <- 0
	wwSetZero(d, MIN2(n, m));
	// u <- a, v <- b
	wwCopy(u, a, n);
	wwCopy(v, b, m);
	// найти максимальное s т.ч. x^s | u и x^s | v
	s = utilMin(2, wwLoZeroBits(u, n), wwLoZeroBits(v, m));
	// u <- u / x^s, v <- v / x^s
	wwShLo(u, n, s);
	n = wwWordSize(u, n);
	wwShLo(v, m, s);
	m = wwWordSize(v, m);
	// итерации
	do
	{
		wwShLo(u, n, wwLoZeroBits(u, n));
		n = wwWordSize(u, n);
		wwShLo(v, m, wwLoZeroBits(v, m));
		m = wwWordSize(v, m);
		// u >= v?
		if (wwCmp2(u, n, v, m) >= 0)
			// u <- u + v
			wwXor2(u, v, m);
		else
			// v <- v + u
			wwXor2(v, u, n);
	}
	while (!wwIsZero(u, n));
	// d <- v
	wwCopy(d, v, m);
	// d <- d * x^s
	wwShHi(d, W_OF_B(wwBitSize(d, m) + s), s);
	// очистка
	CLEAN(s);
}

size_t ppGCD_deep(size_t n, size_t m)
{
	return memSliceSize(
		ppGCD_local(n, m), 
		SIZE_MAX);
}

#define ppExGCD_local(n, m)\
/* aa */	O_OF_W(n),\
/* bb */	O_OF_W(m),\
/* u */		O_OF_W(n),\
/* v */		O_OF_W(m),\
/* da0 */	O_OF_W(m),\
/* db0 */	O_OF_W(n)

void wwCondXor2CT(word b[], word a[], size_t n, size_t mask) {
    for (size_t i = 0; i < n; ++i) {
        b[i] ^= (a[i] & mask);
    }
}

void wwCondSwapCT(word a[], word b[], size_t n, word mask) {
    for (size_t i = 0; i < n; ++i) {
        word t = (a[i] ^ b[i]) & mask;
        a[i] ^= t;
        b[i] ^= t;
    }
}

size_t maxCT(size_t a, size_t b) {
    return a ^ ((a ^ b) & ((size_t)(a > b) - 1));
}

size_t minCT(size_t a, size_t b) {
    return a ^ ((a ^ b) & ((size_t)(a < b) - 1));
}

int divstepsx(int n, int delta, 
              const word* f, const word* g, 
              word* fOut, word* gOut, 
              word* u, word* v, word* q, word* r, 
              int workSize, int matrixSize, void *stack) {
	int g0;
    int f0;
	size_t g0Mask;


    wwSetZero(fOut, workSize);
    wwSetZero(gOut, workSize);
    wwCopy(fOut, f, workSize);
    wwCopy(gOut, g, workSize);
    
    wwSetZero(u, matrixSize); u[0] = 1;
    wwSetZero(v, matrixSize);
    wwSetZero(q, matrixSize);
    wwSetZero(r, matrixSize); r[0] = 1;

    while (n > 0) {
        int g_is_odd = gOut[0] & 1;
        
        size_t do_swap = (delta > 0) & g_is_odd;
        size_t mask = (size_t)(0 - do_swap); 
        delta = (delta ^ (int)mask) + do_swap;

        // if delta > 0 and g[0] != 0: ...
        wwCondSwapCT(fOut, gOut, workSize, mask);
        wwCondSwapCT(u, q, matrixSize, mask);
        wwCondSwapCT(v, r, matrixSize, mask);

		g0 = gOut[0] & 1;
        f0 = fOut[0] & 1;
        delta = 1 + delta;
        
        // (f0 * g - f * g0) / x
        ppMulW(gOut, gOut, workSize, f0, stack);
        ppAddMulW(gOut, fOut, workSize, g0, stack);
        wwShLo(gOut, workSize, 1);

        // (f0 * q - u * g0)
        ppMulW(q, q, matrixSize, f0, stack);
        ppAddMulW(q, u, matrixSize, g0, stack);

        // (f0 * r - v * g0)
        ppMulW(r, r, matrixSize, f0, stack);
        ppAddMulW(r, v, matrixSize, g0, stack);

        /*
            Вместо деления на x делаем умножения.
            Так проще, однако больше памяти, можно
            подумать над решением с делением.
        */
        wwShHi(u, matrixSize, 1);
        wwShHi(v, matrixSize, 1);
        n -= 1;
    }
    
    return delta;
}

// Функция переворачивает все 64 бита в слове (пока только для x64, sizeof(word) == 8)
word wRev(word x) {
    x = ((x & 0x5555555555555555ULL) << 1)  | ((x & 0xAAAAAAAAAAAAAAAAULL) >> 1);
    x = ((x & 0x3333333333333333ULL) << 2)  | ((x & 0xCCCCCCCCCCCCCCCCULL) >> 2);
    x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x & 0xF0F0F0F0F0F0F0F0ULL) >> 4);
    x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x & 0xFF00FF00FF00FF00ULL) >> 8);
    x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x & 0xFFFF0000FFFF0000ULL) >> 16);
    x = ((x & 0x00000000FFFFFFFFULL) << 32) | ((x & 0xFFFFFFFF00000000ULL) >> 32);
    return x;
}

void ppRev(word *dest, const word *src, size_t n, size_t degPlusOne, void *stack) {
    size_t total_bits = n * B_PER_W;
    size_t shiftAmount = total_bits - degPlusOne;

    word *tmp = (word *)stack;

    for (size_t i = 0; i < n; i++) {
        tmp[i] = wRev(src[n - 1 - i]);
    }

    for (size_t i = 0; i < n; i++) {
        dest[i] = tmp[i];
    }

    wwShLo(dest, n, shiftAmount);
}

void ppExGCDCT_new(
  word d[], word da[], word db[],
  const word a[], size_t n,
  const word b[], size_t m,
  void* stack) 
{
    const size_t degA = ppDeg(a, n);
    const size_t degB = ppDeg(b, m);
    const size_t deg = maxCT(degA, degB);
    /*
        Краевой случай: если максимальная степень 0, то это просто константы (1 или 0).
        В поле GF(2) НОД констант a и b равен (a | b).
        if (deg == 0) {
            wwSetZero(d, minCT(n, m));
            wwSetZero(da, n);
            wwSetZero(db, m);
            if (minCT(n, m) > 0) {
                d[0] = a[0] | b[0];
                da[0] = a[0]; 
                db[0] = (~a[0]) & b[0]; // Если оба 1, da=1, db=0
            }
            return;
        }
    */
    const size_t workSize = maxCT(n, m) + 1;
    const size_t matrixSize = W_OF_B(2 * deg) + 1;

    word *f = (word *)stack;
    word *g = f + workSize;
    word *fOut = g + workSize;
    word *gOut = fOut + workSize;
    word *u = gOut + workSize;
    word *v = u + matrixSize;
    word *q = v + matrixSize;
    word *r = q + matrixSize;
    word *calcStack = r + matrixSize;

    wwSetZero(f, workSize);
    wwSetZero(g, workSize);
    wwCopy(f, a, minCT(n, workSize));
    wwCopy(g, b, minCT(m, workSize));

    // Помещаем полином с большей степенью в f
    word needSwap = (degB > degA);
    word swapMask = (size_t)0 - needSwap;
    wwCondSwapCT(f, g, workSize, swapMask);

    /*
        Гарантия deg{g} < deg{f}
        Если исходные степени были равны, мы делаем g = g ^ f.
        Старший бит гарантированно обнулится, и deg(g) станет < deg(f).
    */
    word euqualDeg = (degA == degB);
    word equalDegMask = (size_t)0 - euqualDeg;
    wwCondXor2CT(g, f, workSize, equalDegMask);

    ppRev(f, f, workSize, deg + 1, calcStack);
    ppRev(g, g, workSize, deg, calcStack);

    //divstepx(2 * d - 1, 1, f, g)
    int delta = divstepsx(2 * deg - 1, 1, f, g, fOut, gOut, u, v, q, r, workSize, matrixSize, calcStack);

    size_t k = delta / 2;
    //f.reverse(delta // 2)
    ppRev(fOut, fOut, workSize, k + 1, calcStack);

    ppRev(u, u, matrixSize, deg + k, calcStack);
    ppRev(v, v, matrixSize, deg + k + 1, calcStack);

    wwCondXor2CT(u, v, matrixSize, equalDegMask);

    // Если мы меняли местами a и b, коэффициенты тоже надо поменять местами
    wwCondSwapCT(u, v, matrixSize, swapMask);

    wwCopy(d, fOut, minCT(workSize, minCT(n, m)));

    wwCopy(da, u, m);
    wwCopy(db, v, n);
}

void ppExGCD(word d[], word da[], word db[], const word a[], size_t n,
	const word b[], size_t m, void* stack)
{
	register size_t s;
	size_t nu;
	size_t mv;
	word* aa;			/* [n] */
	word* bb;			/* [m] */
	word* u;			/* [n] */
	word* v;			/* [m] */
	word* da0;			/* [m] */
	word* db0;			/* [n] */
	// pre
	ASSERT(wwIsDisjoint3(da, m, db, n, d, MIN2(n, m)));
	ASSERT(wwIsDisjoint2(a, n, da, m));
	ASSERT(wwIsDisjoint2(b, m, da, m));
	ASSERT(wwIsDisjoint2(a, n, db, n));
	ASSERT(wwIsDisjoint2(b, m, db, n));
	ASSERT(!wwIsZero(a, n) && !wwIsZero(b, m));
	// разметить стек
	memSlice(stack,
		ppExGCD_local(n, m), SIZE_MAX,
		&aa, &bb, &u, &v, &da0, &db0);
	// d <- 0, da0 <- 1, db0 <- 0, da <- 0, db <- 1
	wwSetZero(d, MIN2(n, m));
	wwSetW(da0, m, 1);
	wwSetZero(db0, n);
	wwSetZero(da, m);
	wwSetW(db, n, 1);
	// найти максимальное s т.ч. 2^s | aa и 2^s | bb
	s = utilMin(2, wwLoZeroBits(a, n), wwLoZeroBits(b, m));
	// aa <- a / x^s, bb <- b / x^s
	wwCopy(aa, a, n), wwShLo(aa, n, s), n = wwWordSize(aa, n);
	wwCopy(bb, b, m), wwShLo(bb, m, s), m = wwWordSize(bb, m);
	// u <- aa, v <- bb
	wwCopy(u, aa, n);
	wwCopy(v, bb, m);
	nu = n, mv = m;
	// итерации
	do
	{
		// пока u делится на x
		for (; wwTestBit(u, 0) == 0; wwShLo(u, nu, 1))
			if (wwTestBit(da0, 0) == 0)
			{
				// da0 <- da0 / x, db0 <- db0 / x
				wwShLo(da0, m, 1);
				ASSERT(wwTestBit(db0, 0) == 0);
				wwShLo(db0, n, 1);
			}
			else
			{
				// da0 <- (da0 + bb) / x, db0 <- (db0 + aa) / x
				wwXor2(da0, bb, m), wwShLo(da0, m, 1);
				ASSERT(wwTestBit(db0, 0) == 1);
				wwXor2(db0, aa, n), wwShLo(db0, n, 1);
			}
		// пока v делится на x
		for (; wwTestBit(v, 0) == 0; wwShLo(v, mv, 1))
			if (wwTestBit(da, 0) == 0)
			{
				// da <- da / x, db <- db / x
				wwShLo(da, m, 1);
				ASSERT(wwTestBit(db, 0) == 0);
				wwShLo(db, n, 1);
			}
			else
			{
				// da <- (da + bb) / x, db <- (db + aa) / x
				wwXor2(da, bb, m), wwShLo(da, m, 1);
				ASSERT(wwTestBit(db, 0) == 1);
				wwXor2(db, aa, n), wwShLo(db, n, 1);
			}
		// нормализация
		nu = wwWordSize(u, nu);
		mv = wwWordSize(v, mv);
		// u >= v?
		if (wwCmp2(u, nu, v, mv) >= 0)
		{
			// u <- u + v, da0 <- da0 + da, db0 <- db0 + db
			wwXor2(u, v, mv);
			wwXor2(da0, da, m);
			wwXor2(db0, db, n);
		}
		else
		{
			// v <- v + u, da <- da + da0, db <- db + db0
			wwXor2(v, u, nu);
			wwXor2(da, da0, m);
			wwXor2(db, db0, n);
		}
	}
	while (!wwIsZero(u, nu));
	// d <- v
	wwCopy(d, v, m);
	// d <- d * 2^s
	wwShHi(d, W_OF_B(wwBitSize(d, m) + s), s);
	// очистка
	CLEAN(s);
}

size_t ppExGCD_deep(size_t n, size_t m)
{
	return memSliceSize(
		ppExGCD_local(n, m), 
		SIZE_MAX);
}

