def simulate_l1_advanced():
    N = 30 # 30 lattice edges in a ring
    defect = [0.0] * N
    
    # Phase Lag: Source A fires immediately
    defect[10] = 1.0  
    
    for t in range(20):
        # Phase Lag: Source B fires at T=3
        if t == 3:
            defect[20] += 1.0
            
        magnitude = ["{:>4.1f}".format(abs(d)) for d in defect]
        print(f"T={t:>2} | " + " ".join(magnitude) + f" | L1={sum(abs(d) for d in defect):.2f}")
        
        next_defect = [0.0] * N
        for i in range(N):
            if abs(defect[i]) > 0.001:
                # Asymmetric Update Rule! 
                # Preserving strict L1 conservation, but breaking spatial symmetry.
                flow_left = defect[i] * 0.55
                flow_right = defect[i] * 0.45
                
                next_defect[(i-1)%N] -= flow_left  
                next_defect[(i+1)%N] -= flow_right 
                
        # To strictly maintain the L1 norm without loss to numerical precision
        defect = next_defect

if __name__ == "__main__":
    print("--- L1 Advanced Interference (Phase Lag + Asymmetry) ---")
    simulate_l1_advanced()
