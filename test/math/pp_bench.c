/*
*******************************************************************************
\file pp_bench.c
\brief Benchmarks for extended GCD for polynomials
\project bee2/test
\license Licensed under the Apache License, Version 2.0 (see LICENSE.txt).
*******************************************************************************
*/

#include <stdio.h>
#include <bee2/core/blob.h>
#include <bee2/core/prng.h>
#include <bee2/core/tm.h>
#include <bee2/core/util.h>
#include <bee2/math/ww.h>
#include <bee2/math/pp.h>
#include <bee2/core/word.h>
/*
*******************************************************************************
Оценка производительности ppExGCD и ppExGCDCT
*******************************************************************************
*/

bool_t ppBench()
{
    enum {n = 8};
    word a[n];
	word b[n];
    word mod[n];
    word d[n];
    word dCT[n];
    word da[n];
    word db[n];
    word temp[2 * n];
    word dCheck[2 * n];
    const size_t reps = 10000;

	void* state;
	octet* combo_state;		/* [prngCOMBO_keep()] */
	void* stack;
	// создать состояние
	state = blobCreate2(
		prngCOMBO_keep(),
		utilMax(2,
			ppExGCD_deep(n, n), 
            ppExGCDCT_deep(n, n)),
		SIZE_MAX,
		&combo_state, &stack);
	if (state == 0)
		return FALSE;
	// создать генератор COMBO
	prngCOMBOStart(combo_state, utilNonce32());

	printf("ppBench::\n");
	{
		size_t i;
		tm_ticks_t ticks = 0;
		tm_ticks_t startTicks = 0;
		// ppExGCD
		{
            #define COMBOSTEP \
                prngCOMBOStepR(a, O_OF_W(n), state); \
		        prngCOMBOStepR(b, O_OF_W(n), state); \
		        prngCOMBOStepR(mod, O_OF_W(n), state); \
                if (mod[n - 1] == 0) \
			        mod[n - 1] = WORD_MAX; \
                mod[0] |= 1;\
                \
                ppMod(a, a, n, mod, n, stack); \
                ppMod(b, b, n, mod, n, stack); \
				a[0] |= 1; b[0] |= 1

			#define CHECK \
				ppMul(dCheck, a, n, da, n, stack); \
        		ppMul(temp, b, n, db, n, stack); \
        		wwXor2(dCheck, temp, 2 * n); \
				\
				if(memCmp(dCheck, d, O_OF_W(n)) != 0) { \
					printf("  ppExGCDCT: FAILURE!\n"); \
					return FALSE; \
				}

			for (i = 0; i < reps; ++i)
			{
                /*
                    Взято из pp_test.c
                */
				COMBOSTEP;

               	startTicks = tmTicks();
                ppExGCD(d, da, db, a, n, b, n, stack);
                ticks += (tmTicks() - startTicks);

				CHECK;
				
			}
			printf("  ppExGCD:                   %u cycles/gcd [%u gcd/sec]\n",
				(unsigned)(ticks / reps),
				(unsigned)tmSpeed(reps, ticks));
		}
		// ppExGCDCT
        {
			ticks = 0;
			for (i = 0; i < reps; ++i)
			{
                COMBOSTEP;
				ppGCD(d, a, n, b, n, stack);
                startTicks = tmTicks();
                ppExGCDCT(dCT, da, db, a, n, b, n, stack);
                ticks += (tmTicks() - startTicks);

				CHECK;
			}
			printf("  ppExGCDCT:                   %u cycles/gcd [%u gcd/sec]\n",
				(unsigned)(ticks / reps),
				(unsigned)tmSpeed(reps, ticks));
		}
	}
	// завершение
	blobClose(state);
	return TRUE;
}