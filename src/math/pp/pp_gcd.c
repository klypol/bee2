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

// Вспомогательные статические функции (Constant-Time)
static void ppCondXor2CT(word b[], const word a[], size_t n, word mask) {
    size_t i;
    for (i = 0; i < n; ++i) {
        b[i] ^= (a[i] & mask);
    }
}

static void ppCondSwapCT(word a[], word b[], size_t n, word mask) {
    size_t i;
    for (i = 0; i < n; ++i) {
        word t = (a[i] ^ b[i]) & mask;
        a[i] ^= t;
        b[i] ^= t;
    }
}

// Реверс бит в слове (адаптировано под Bee2)
static word wRev(word x) {
#if (B_PER_W == 64)
    x = ((x & 0x5555555555555555ULL) << 1)  | ((x & 0xAAAAAAAAAAAAAAAAULL) >> 1);
    x = ((x & 0x3333333333333333ULL) << 2)  | ((x & 0xCCCCCCCCCCCCCCCCULL) >> 2);
    x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x & 0xF0F0F0F0F0F0F0F0ULL) >> 4);
    x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x & 0xFF00FF00FF00FF00ULL) >> 8);
    x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x & 0xFFFF0000FFFF0000ULL) >> 16);
    x = ((x & 0x00000000FFFFFFFFULL) << 32) | ((x & 0xFFFFFFFF00000000ULL) >> 32);
#else
    x = ((x & 0x55555555UL) << 1) | ((x & 0xAAAAAAAAUL) >> 1);
    x = ((x & 0x33333333UL) << 2) | ((x & 0xCCCCCCCCUL) >> 2);
    x = ((x & 0x0F0F0F0FUL) << 4) | ((x & 0xF0F0F0F0UL) >> 4);
    x = ((x & 0x00FF00FFUL) << 8) | ((x & 0xFF00FF00UL) >> 8);
    x = ((x & 0x0000FFFFUL) << 16) | ((x & 0xFFFF0000UL) >> 16);
#endif
    return x;
}

static void ppRev(word *dest, const word *src, size_t n, size_t degPlusOne, void *stack) {
    size_t i;
    size_t shiftAmount = n * B_PER_W - degPlusOne;
    word *tmp = (word *)stack;
    for (i = 0; i < n; i++) {
        tmp[i] = wRev(src[n - 1 - i]);
    }
    wwCopy(dest, tmp, n);
    wwShLo(dest, n, shiftAmount);
}

// Основной шаг алгоритма divsteps
static int ppDivstepsxCT(int n, int delta, word* fOut, word* gOut, 
                        word* u, word* v, word* q, word* r, 
                        size_t workSize, size_t matrixSize, void *stack) {
    while (n > 0) {
        word g0 = gOut[0] & 1;
        word do_swap = (word)((delta > 0) & g0);
        word mask = (word)(0 - do_swap);
        
        delta = (delta ^ (int)mask) + (int)do_swap;
        ppCondSwapCT(fOut, gOut, workSize, mask);
        ppCondSwapCT(u, q, matrixSize, mask);
        ppCondSwapCT(v, r, matrixSize, mask);

        g0 = gOut[0] & 1;
        word f0 = fOut[0] & 1;
        delta = 1 + delta;
        
        ppMulW(gOut, gOut, workSize, f0, stack);
        ppAddMulW(gOut, fOut, workSize, g0, stack);
        wwShLo(gOut, workSize, 1);

        ppMulW(q, q, matrixSize, f0, stack);
        ppAddMulW(q, u, matrixSize, g0, stack);

        ppMulW(r, r, matrixSize, f0, stack);
        ppAddMulW(r, v, matrixSize, g0, stack);

        wwShHi(u, matrixSize, 1);
        wwShHi(v, matrixSize, 1);
        n -= 1;
    }
    return delta;
}

// Экспортируемая функция
void ppExGCDCT_new(word d[], word da[], word db[],
                  const word a[], size_t n,
                  const word b[], size_t m,
                  void* stack) {
    size_t degA = ppDeg(a, n);
    size_t degB = ppDeg(b, m);
    size_t deg = (degA > degB) ? degA : degB;
    
    size_t workSize = ((n > m) ? n : m) + 1;
    size_t matrixSize = W_OF_B(2 * deg) + 1;

    word *f = (word *)stack;
    word *g = f + workSize;
    word *fOut = g + workSize;
    word *gOut = fOut + workSize;
    word *u = gOut + workSize;
    word *v = u + matrixSize;
    word *q = v + matrixSize;
    word *r = q + matrixSize;
    void *calcStack = r + matrixSize;

    wwSetZero(f, workSize);
    wwSetZero(g, workSize);
    wwCopy(f, a, n);
    wwCopy(g, b, m);

    word swapMask = (word)(0 - (degB > degA));
    ppCondSwapCT(f, g, workSize, swapMask);

    word equalDegMask = (word)(0 - (degA == degB));
    ppCondXor2CT(g, f, workSize, equalDegMask);

    ppRev(f, f, workSize, deg + 1, calcStack);
    ppRev(g, g, workSize, deg, calcStack);

    wwSetZero(u, matrixSize); u[0] = 1;
    wwSetZero(v, matrixSize);
    wwSetZero(q, matrixSize);
    wwSetZero(r, matrixSize); r[0] = 1;

    int delta = ppDivstepsxCT(2 * (int)deg - 1, 1, f, g, u, v, q, r, workSize, matrixSize, calcStack);

    size_t k = (size_t)(delta / 2);
    ppRev(fOut, f, workSize, k + 1, calcStack);
    ppRev(u, u, matrixSize, deg + k, calcStack);
    ppRev(v, v, matrixSize, deg + k + 1, calcStack);

    ppCondXor2CT(u, v, matrixSize, equalDegMask);
    ppCondSwapCT(u, v, matrixSize, swapMask);

    wwCopy(d, fOut, (n < m) ? n : m);
    wwCopy(da, u, m);
    wwCopy(db, v, n);
}

// Определение глубины стека
size_t ppExGCDCT_deep(size_t n, size_t m) {
    size_t deg = (n > m ? n : m) * B_PER_W;
    size_t workSize = (n > m ? n : m) + 1;
    size_t matrixSize = W_OF_B(2 * deg) + 1;
    return (4 * workSize + 4 * matrixSize + workSize) * sizeof(word) + 256;
}
