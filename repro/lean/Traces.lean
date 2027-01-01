import LinearHeight
open Paren Paren.Tight.Replay

-- D, 10 leaves, cap 4, 2 rotations.
#eval ("D", check 4 ((((o ◇ o) ◇ o) ◇ (o ◇ o)) ◇ (((o ◇ o) ◇ o) ◇ (o ◇ o))) (((o ◇ o) ◇ (o ◇ (o ◇ o))) ◇ ((o ◇ o) ◇ (o ◇ (o ◇ o)))) [3, 6])

-- T, 9 leaves, cap 4, 5 rotations.
#eval ("T", check 4 (((o ◇ o) ◇ o) ◇ ((o ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ o))) (((o ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o))) ◇ (o ◇ (o ◇ o))) [0, 2, 1, 6, 0])

-- U, 10 leaves, cap 4, 1 rotations.
#eval ("U", check 4 (((o ◇ o) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o)))) ((((o ◇ o) ◇ (o ◇ o)) ◇ (o ◇ o)) ◇ ((o ◇ o) ◇ (o ◇ o))) [0])

-- F, 6 leaves, cap 4, 36 rotations.
#eval ("F", check 4 ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) ((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ o) [1, 3, 2, 0, 2, 1, 0, 2, 3, 2, 1, 0, 2, 1, 2, 0, 2, 1, 3, 0, 1, 3, 0, 1, 2, 0, 0, 3, 0, 0, 3, 0, 2, 3, 1, 0])

-- shortcut, 6 leaves, cap 4, 2 rotations.
#eval ("shortcut", check 4 ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) ((((o ◇ o) ◇ (o ◇ o)) ◇ o) ◇ o) [0, 0])

-- sparse, 11 leaves, cap 10, 61 rotations.
#eval ("sparse", check 10 (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ (o ◇ o)))))))))) ((((((((((o ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) ◇ o) [5, 7, 6, 6, 8, 8, 5, 7, 3, 1, 6, 3, 0, 0, 4, 7, 0, 7, 4, 5, 6, 2, 0, 8, 7, 6, 8, 8, 7, 8, 6, 8, 5, 7, 8, 7, 6, 8, 7, 5, 7, 8, 6, 8, 5, 6, 7, 5, 5, 8, 5, 8, 6, 7, 6, 8, 8, 6, 5, 7, 5])

-- forced, 6 leaves, cap 4, 4 rotations.
#eval ("forced", check 4 ((o ◇ (o ◇ o)) ◇ (o ◇ (o ◇ o))) ((o ◇ o) ◇ ((o ◇ o) ◇ (o ◇ o))) [1, 3, 0, 2])

-- tiny, 5 leaves, cap 3, 3 rotations.
#eval ("tiny", check 3 ((o ◇ o) ◇ (o ◇ (o ◇ o))) (o ◇ ((o ◇ o) ◇ (o ◇ o))) [0, 2, 0])
