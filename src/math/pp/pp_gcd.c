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
#include "bee2/math/pp.h"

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

void ppMulWCT(word a, word b, word *res_lo, word *res_hi) {
    word lo = 0, hi = 0;
    word mask = (size_t)0 - (b & 1);
    lo ^= a & mask;
    for (int i = 1; i < B_PER_W; i++) {
        word mask = (size_t)0 - ((b >> i) & 1);
        lo ^= (a << i) & mask;
        hi ^= (a >> (B_PER_W - i)) & mask;
    }
    *res_lo = lo;
    *res_hi = hi;
}

// Векторное умножение полинома a[words] на полином-слово u.
// Результат всегда занимает на 1 слово больше (words + 1).
void ppMulWordCT(word *b, const word *a, size_t words, word u) {
    word carry;
    
    wwSetZero(b, words + 1);
    carry = 0;
    for (size_t i = 0; i < words; i++) {
        word lo = 0, hi = 0;
        ppMulWCT(a[i], u, &lo, &hi);
        b[i] ^= lo ^ carry;
        carry = hi;
    }
    b[words] ^= carry;
}

int divstepsMini(int n_steps, int delta, word wordF, word wordG,
                  word *outU, word *outV, word *outQ, word *outR) {
    word u = 1, v = 0, q = 0, r = 1; // Единичная матрица 2x2
    
    for (int i = 0; i < n_steps; i++) {
        word g0 = wordG & 1;
        word do_swap = (delta > 0) & g0;
        word swap_mask = (size_t)0 - do_swap;
        word tf, tu, tv, g0_mask;
        delta = (delta ^ (int)swap_mask) + do_swap;

        // CT Swap для f и g
        tf = wordF ^ wordG; wordF ^= tf & swap_mask; wordG ^= tf & swap_mask;
        // CT Swap для матрицы
        tu = u ^ q;     u ^= tu & swap_mask;   q ^= tu & swap_mask;
        tv = v ^ r;     v ^= tv & swap_mask;   r ^= tv & swap_mask;

        g0 = wordG & 1;
        g0_mask = (word)0 - g0;

        // Обновление f и g (g делится на x, поэтому сдвиг вправо)
        wordG ^= (wordF & g0_mask);
        wordG >>= 1;

        // Обновление матрицы
        q ^= (u & g0_mask);
        r ^= (v & g0_mask);

        // U и V умножаются на x (поэтому сдвиг влево)
        u <<= 1;
        v <<= 1;
        delta++;
    }
    
    *outU = u; *outV = v; *outQ = q; *outR = r;
    return delta;
}

int divstepsx2(int n, int delta, 
              const word* fIn, const word* gIn, 
              word* f, word* g, 
              word* U, word* V, word* Q, word* R, 
              size_t workSize, size_t matrixSize, void *stack) {
    const size_t CHUNK = B_PER_W - 1;
    word *tempF, *tempG, *tempU, *tempV, *tempQ, *tempR, *tTmp;

    wwCopy(f, fIn, workSize);
    wwCopy(g, gIn, workSize);
    
    wwSetZero(U, matrixSize); U[0] = 1;
    wwSetZero(V, matrixSize);
    wwSetZero(Q, matrixSize);
    wwSetZero(R, matrixSize); R[0] = 1;

    // Распределяем память для промежуточных вычислений.
    // +1 нужен, так как умножение на слово может вылезти в следующий разряд
    tempF = (word *)stack;
    tempG = tempF + workSize + 1;
    tempU = tempG + workSize + 1;
    tempV = tempU + matrixSize + 1;
    tempQ = tempV + matrixSize + 1;
    tempR = tempQ + matrixSize + 1;
    tTmp = tempR + matrixSize + 1;

    // Безопасный размер прыжка 

    while (n > 0) {
        int steps = minCT(CHUNK, n);
        
        word f0 = f[0];
        word g0 = g[0];
        word u, v, q, r;

        // Считаем матрицу перехода в регистрах
        delta = divstepsMini(steps, delta, f0, g0, &u, &v, &q, &r);

        // Обновляем большие F и G: tempF = F*u + G*v
        ppMulWordCT(tempF, f, workSize, u);
        ppMulWordCT(tTmp, g, workSize, v);
        wwXor2(tempF, tTmp, workSize);
        
        // tempG = F*q + G*r
        ppMulWordCT(tempG, f, workSize, q);
        ppMulWordCT(tTmp, g, workSize, r);
        wwXor2(tempG, tTmp, workSize);

        // Делим на x^steps (сдвиг вправо на steps бит)
        wwShLo(tempF, workSize + 1, steps);
        wwShLo(tempG, workSize + 1, steps);
        
        // Теперь отсекаем старшее слово (оно стало нулем после сдвига)
        wwCopy(f, tempF, workSize);
        wwCopy(g, tempG, workSize);

        // newU = u*U + v*Q
        ppMulWordCT(tempU, U, matrixSize, u);
        ppMulWordCT(tTmp, Q, matrixSize, v);
        wwXor2(tempU, tTmp, matrixSize);

        // newV = u*V + v*R
        ppMulWordCT(tempV, V, matrixSize, u);
        ppMulWordCT(tTmp, R, matrixSize, v);
        wwXor2(tempV, tTmp, matrixSize);

        // newQ = q*U + r*Q
        ppMulWordCT(tempQ, U, matrixSize, q);
        ppMulWordCT(tTmp, Q, matrixSize, r);
        wwXor2(tempQ, tTmp, matrixSize);

        // newR = q*V + r*R
        ppMulWordCT(tempR, V, matrixSize, q);
        ppMulWordCT(tTmp, R, matrixSize, r);
        wwXor2(tempR, tTmp, matrixSize);

        wwCopy(U, tempU, matrixSize);
        wwCopy(V, tempV, matrixSize);
        wwCopy(Q, tempQ, matrixSize);
        wwCopy(R, tempR, matrixSize);

        n -= steps;
    }

    return delta;
}

// Функция переворачивает все биты в слове (пока только для x64/x32)
word wRev(word x) {
#if B_PER_W == 64
    x = ((x & 0x5555555555555555ULL) << 1)  | ((x & 0xAAAAAAAAAAAAAAAAULL) >> 1);
    x = ((x & 0x3333333333333333ULL) << 2)  | ((x & 0xCCCCCCCCCCCCCCCCULL) >> 2);
    x = ((x & 0x0F0F0F0F0F0F0F0FULL) << 4)  | ((x & 0xF0F0F0F0F0F0F0F0ULL) >> 4);
    x = ((x & 0x00FF00FF00FF00FFULL) << 8)  | ((x & 0xFF00FF00FF00FF00ULL) >> 8);
    x = ((x & 0x0000FFFF0000FFFFULL) << 16) | ((x & 0xFFFF0000FFFF0000ULL) >> 16);
    x = ((x & 0x00000000FFFFFFFFULL) << 32) | ((x & 0xFFFFFFFF00000000ULL) >> 32);
#elif B_PER_W == 32
    x = ((x & 0x55555555U) << 1)  | ((x & 0xAAAAAAAAU) >> 1);
    x = ((x & 0x33333333U) << 2)  | ((x & 0xCCCCCCCCU) >> 2);
    x = ((x & 0x0F0F0F0FU) << 4)  | ((x & 0xF0F0F0F0U) >> 4);
    x = ((x & 0x00FF00FFU) << 8)  | ((x & 0xFF00FF00U) >> 8);
    x = ((x & 0x0000FFFFU) << 16) | ((x & 0xFFFF0000U) >> 16);
#endif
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

void ppExGCDCT(
  word d[], word da[], word db[],
  const word a[], size_t n,
  const word b[], size_t m,
  void* stack) 
{
    const size_t degA = ppDeg(a, n);
    const size_t degB = ppDeg(b, m);
    const size_t deg = maxCT(degA, degB);
    /*
        Не знаю, нужен он тут или нет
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
    const size_t daCopySize = minCT(matrixSize, m);
    const size_t dbCopySize = minCT(matrixSize, n);

    word *f = (word *)stack;
    word *g = f + workSize;
    word *fOut = g + workSize;
    word *gOut = fOut + workSize;
    word *u = gOut + workSize;
    word *v = u + matrixSize;
    word *q = v + matrixSize;
    word *r = q + matrixSize;
    word *calcStack = r + matrixSize;

    word needSwap, swapMask, equalDeg, equalDegMask;
    int delta;
    size_t k;

    wwSetZero(f, workSize);
    wwSetZero(g, workSize);
    wwCopy(f, a, minCT(n, workSize));
    wwCopy(g, b, minCT(m, workSize));

    // Помещаем полином с большей степенью в f
    needSwap = (degB > degA);
    swapMask = (size_t)0 - needSwap;
    wwCondSwapCT(f, g, workSize, swapMask);

    /*
        Гарантия deg{g} < deg{f}
        Если исходные степени были равны, мы делаем g = g ^ f.
        Старший бит гарантированно обнулится, и deg(g) станет < deg(f).
    */
    equalDeg = (degA == degB);
    equalDegMask = (size_t)0 - equalDeg;
    wwCondXor2CT(g, f, workSize, equalDegMask);

    ppRev(f, f, workSize, deg + 1, calcStack);
    ppRev(g, g, workSize, deg, calcStack);

    //divstepx(2 * d - 1, 1, f, g)
    delta = divstepsx2(2 * deg - 1, 1, f, g, fOut, gOut, u, v, q, r, workSize, matrixSize, calcStack);

    k = delta / 2;
    //f.reverse(delta // 2)
    ppRev(fOut, fOut, workSize, k + 1, calcStack);

    ppRev(u, u, matrixSize, deg + k, calcStack);
    ppRev(v, v, matrixSize, deg + k + 1, calcStack);

    wwCondXor2CT(u, v, matrixSize, equalDegMask);

    // Если мы меняли местами a и b, коэффициенты тоже надо поменять местами
    wwCondSwapCT(u, v, matrixSize, swapMask);

    wwCopy(d, fOut, minCT(workSize, minCT(n, m)));

    wwCopy(da, u, daCopySize);
    wwCopy(db, v, dbCopySize);
}

#define ppExGCDCT_WORK_WORDS(n, m)   (maxCT((n), (m)) + 1)
#define ppExGCDCT_MATRIX_WORDS(n, m) (2 * maxCT((n), (m)) + 1)

#define ppExGCDCT_local(workSize, matrixSize) \
/* f    */  O_OF_W(workSize),\
/* g    */  O_OF_W(workSize),\
/* fOut */  O_OF_W(workSize),\
/* gOut */  O_OF_W(workSize),\
/* u    */  O_OF_W(matrixSize),\
/* v    */  O_OF_W(matrixSize),\
/* q    */  O_OF_W(matrixSize),\
/* r    */  O_OF_W(matrixSize)

#define divstepsx2_local(workSize, matrixSize) \
/* tempF */ O_OF_W((workSize) + 1),\
/* tempG */ O_OF_W((workSize) + 1),\
/* tempU */ O_OF_W((matrixSize) + 1),\
/* tempV */ O_OF_W((matrixSize) + 1),\
/* tempQ */ O_OF_W((matrixSize) + 1),\
/* t_R   */ O_OF_W((matrixSize) + 1),\
/* tTmp  */ O_OF_W((matrixSize) + 1)

#define ppExGCDCT_deep_list(n, m) \
    ppExGCDCT_local(ppExGCDCT_WORK_WORDS(n, m), ppExGCDCT_MATRIX_WORDS(n, m)), \
    divstepsx2_local(ppExGCDCT_WORK_WORDS(n, m), ppExGCDCT_MATRIX_WORDS(n, m))

size_t ppExGCDCT_deep(size_t n, size_t m)
{
    return memSliceSize(
        ppExGCDCT_deep_list(n, m), 
        SIZE_MAX
    );
}
