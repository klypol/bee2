#include "bee2/core/file.h"
#include "bee2/defs.h"
#include <stdio.h>
#include <bee2/core/blob.h>
#include <bee2/core/prng.h>
#include <bee2/core/tm.h>
#include <bee2/core/util.h>
#include <bee2/math/ww.h>
#include <bee2/math/pp.h>
#include <bee2/math/zz.h>
#include <bee2/core/word.h>
#include <bee2/crypto/bels.h>

/*
    Провереям между собой многочлены 
    f(x) = 0x87...
    f(x) = 0x87....
    f(x) = 0x2504....
*/
bool_t ppTestSTDParams() {
    enum { 
        n128 = W_OF_B(128),  
        n192 = W_OF_B(192),
        n256 = W_OF_B(256) 
    };
    word p128[n128];
    word p192[n192];
    word p256[n256];
    word d[n256] = {0};
    word dCT[n256] = {0};
    word da[n256] = {0};
    word db[n256] = {0};
    word temp[2 * n256];
    word dCheck[2 * n256];
    void *stack;

    //Стандартные параметры из СТБ 34.101.60
    belsStdM((octet *)p128, O_OF_W(n128), 0);
    belsStdM((octet *)p192, O_OF_W(n192), 0);
    belsStdM((octet *)p256, O_OF_W(n256), 0);

    stack = blobCreate(ppExGCDCT_deep(n256, n256));

    #define CHECKSTD(size1, size2) \
                memSetZero(dCheck, O_OF_W(2 * n256)); \
                memSetZero(temp, O_OF_W(2 * n256)); \
				ppMul(dCheck, p##size1, n##size1, da, n##size2, stack); \
        		ppMul(temp, p##size2, n##size2, db, n##size1, stack); \
        		wwXor2(dCheck, temp, 2 * n256); \
				\
				if(memCmp(dCheck, d, O_OF_W(n##size1)) != 0 || memCmp(d, dCT, O_OF_W(n##size1)) != 0) { \
					printf("STD polnomials test: FAILURE!\n"); \
                    blobClose(stack);\
					return FALSE; \
				}

    ppGCD(d, p128, n128, p256, n256, stack);
    ppExGCDCT(dCT, da, db, p128, n128, p256, n256, stack);
    CHECKSTD(128, 256);

    ppGCD(d, p128, n128, p192, n192, stack);
    ppExGCDCT(dCT, da, db, p128, n128, p192, n192, stack);
    CHECKSTD(128, 192);

    ppGCD(d, p192, n192, p256, n256, stack);
    ppExGCDCT(dCT, da, db, p192, n192, p256, n256, stack);
    CHECKSTD(192, 256);

    printf("STD polnomials test: SUCCESS!\n");

    blobClose(stack);
    return TRUE;
}

/*
    Провереям между собой числа 
    p = 2^256 − 189
    p = 2^384 - 317
    p = 2^512 - 569
*/
bool_t zzTestSTDParams() {
    enum { 
        n256 = W_OF_B(256),  
        n384 = W_OF_B(384),
        n512 = W_OF_B(512) 
    };
    word z256[n256];
    word z384[n384];
    word z512[n512];
    word d[n512] = {0};
    word dCT[n512] = {0};
    word da[n512] = {0};
    word db[n512] = {0};
    word temp[2 * n512];
    word dCheck[2 * n512];
    void *stack;

    //p = 2^256 − 189
    memSet(z256, 0xFF, O_OF_W(n256));
    zzSubW2(z256, n256, 188);

    //p = 2^384 − 317
    memSet(z384, 0xFF, O_OF_W(n384));
    zzSubW2(z384, n256, 316);

    //p = 2^512 − 569
    memSet(z512, 0xFF, O_OF_W(n512));
    zzSubW2(z512, n256, 568);

    stack = blobCreate(zzExGCDCT_deep(n512, n512));

    #define ZZCHECKSTD(size1, size2) \
                memSetZero(dCheck, O_OF_W(2 * n512)); \
                memSetZero(temp, O_OF_W(2 * n512)); \
				zzMul(dCheck, z##size1, n##size1, da, n##size2, stack); \
        		zzMul(temp, z##size2, n##size2, db, n##size1, stack); \
        		zzSub2(dCheck, temp, 2 * n512); \
				\
				if(memCmp(dCheck, d, O_OF_W(n##size1)) != 0 || memCmp(d, dCT, O_OF_W(n##size1)) != 0) { \
					printf("STD number test: FAILURE!\n"); \
                    blobClose(stack);\
					return FALSE; \
				}

    zzGCD(d, z256, n256, z512, n512, stack);
    zzExGCDCT(dCT, da, db, z256, n256, z512, n512, stack);
    ZZCHECKSTD(256, 512);

    zzGCD(d, z256, n256, z384, n384, stack);
    zzExGCDCT(dCT, da, db, z256, n256, z384, n384, stack);
    ZZCHECKSTD(256, 384);

    zzGCD(d, z384, n384, z512, n512, stack);
    zzExGCDCT(dCT, da, db, z384, n384, z512, n512, stack);
    ZZCHECKSTD(384, 512);

    printf("STD number test: SUCCESS!\n");

    blobClose(stack);
    return TRUE;
}

typedef void(*exGCDFunc)(word[], word[], word[], const word[], size_t, const word[], size_t, void*);
typedef void(*GCDFunc)(word[], const word[], size_t, const word[], size_t, void*);
typedef bool_t (*checkBezu)(word[], word[], word[], word[], word[], word[], word[], size_t, void *);

bool_t checkBezuPP(word d[], word dCheck[], word temp[], word a[], word b[], word da[], word db[], size_t n, void *stack) {
    ppMul(dCheck, a, n, da, n, stack);
    ppMul(temp, b, n, db, n, stack);
    wwXor2(dCheck, temp, 2 * n);
    if(memCmp(dCheck, d, O_OF_W(n)) != 0) {
        return FALSE;
    }

    return TRUE;
}

bool_t checkBezuZZ(word d[], word dCheck[], word temp[], word a[], word b[], word da[], word db[], size_t n, void *stack) {
    zzMul(dCheck, a, n, da, n, stack);
    zzMul(temp, b, n, db, n, stack);
    zzSub2(dCheck, temp, 2 * n);
    if(memCmp(dCheck, d, O_OF_W(n)) != 0) {
        return FALSE;
    }

    return TRUE;
}


bool_t benchExGCD(int n, size_t(*exDeep)(size_t, size_t), size_t(*exCTDeep)(size_t, size_t), exGCDFunc exGCD, exGCDFunc exGCDCT, GCDFunc GCD, checkBezu check, const char* name) {
    word *a;
	word *b;
    word *d;
    word *dCT;
    word *da;
    word *db;
    word *temp;
    word *dCheck;
    const size_t reps = 10000;

	void *state;
	octet *combo_state;		/* [prngCOMBO_keep()] */
    void *data;
    void *stack;

	//создать состояние
	state = blobCreate2(
		prngCOMBO_keep(), O_OF_W(10 * n),
		utilMax(2,
			exDeep(n, n), 
            exCTDeep(n, n)),
		SIZE_MAX,
		&combo_state, &data, &stack);
	if (state == 0)
		return 1;

    a = (word *)data;
    b = a + n;
    d = b + n;
    dCT = d + n;
    da = dCT + n;
    db = da + n;
    temp = db + n;
    dCheck = temp + 2 * n;

	// создать генератор COMBO
	prngCOMBOStart(combo_state, utilNonce32());

	printf("%s Bench(%llubit)::\n", name, B_OF_W(n));
	{
		size_t i;
		tm_ticks_t ticks = 0;
		tm_ticks_t startTicks = 0;
        tm_ticks_t delta = 0;
		// ppExGCD
		{
            /*
                Взято из pp_test.c
            */
            #define COMBOSTEP \
                prngCOMBOStepR(a, O_OF_W(n), combo_state); \
		        prngCOMBOStepR(b, O_OF_W(n), combo_state); \
				a[0] |= 1; b[0] |= 1

			for (i = 0; i < reps; ++i)
			{
				COMBOSTEP;

               	startTicks = tmTicks();
                exGCD(d, da, db, a, n, b, n, stack);
                delta = (tmTicks() - startTicks);
                ticks += delta;

				if(!check(d, dCheck, temp, a, b, da, db, n, stack)) {
                    printf("  %s: FAILURE!\n", name);
                    blobClose(state);
                    return FALSE;
                }
				
			}
			printf("  %s:                   %u cycles/gcd [%u gcd/sec]\n",
                name,
				(unsigned)(ticks / reps),
				(unsigned)tmSpeed(reps, ticks));
		}
		// ppExGCDCT
        {
			ticks = 0;
			for (i = 0; i < reps; ++i)
			{
                COMBOSTEP;

				GCD(d, a, n, b, n, stack);
                startTicks = tmTicks();
                exGCDCT(dCT, da, db, a, n, b, n, stack);;
                delta = (tmTicks() - startTicks);
                ticks += delta;

                if(!check(d, dCheck, temp, a, b, da, db, n, stack)) {
                    printf("  %sCT: FAILURE!\n", name);
                    blobClose(state);
                    return FALSE;
                }
			}
			printf("  %sCT:                   %u cycles/gcd [%u gcd/sec]\n", 
                name,
				(unsigned)(ticks / reps),
				(unsigned)tmSpeed(reps, ticks));
		}
	}
	// завершение
	blobClose(state);
	return TRUE;
}

int main ()
{
    if(!ppTestSTDParams()) {
        return 1;
    }

    if(!zzTestSTDParams()) {
        return 1;
    }
	
    for(int i = 2; i <= 4; ++i) {
        benchExGCD(W_OF_B(i * 64), ppExGCD_deep, ppExGCDCT_deep, ppExGCD, ppExGCDCT, ppGCD, checkBezuPP, "ppExGCD");
    }

    for(int i = 2; i <= 4; ++i) {
        benchExGCD(W_OF_B(i * 64), zzExGCD_deep, zzExGCDCT_deep, zzExGCD, zzExGCDCT, zzGCD, checkBezuZZ, "zzExGCD");
    }

	return 0;
}