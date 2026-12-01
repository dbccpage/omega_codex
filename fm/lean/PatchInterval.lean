import BlackHoles.HappyMincut

open BlackHoles.HappyMincut
#eval allIntervals380.find? (fun p => intervalEntropy p.1 p.2 != intervalMincut p.1 p.2)
#eval (allIntervals380.find? (fun p => intervalEntropy p.1 p.2 != intervalMincut p.1 p.2)).map fun p => (intervalEntropy p.1 p.2, intervalMincut p.1 p.2)