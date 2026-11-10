def simulate_sweep():
    N = 30
    asym_values = [0.50, 0.51, 0.53, 0.55, 0.58, 0.60]
    
    print(f"{'Asym':<5} | Final State at T=25")
    print("-" * 120)
    
    for asym in asym_values:
        defect = [0.0] * N
        defect[10] = 1.0  
        
        for t in range(25):
            if t == 3:
                defect[20] += 1.0
                
            next_defect = [0.0] * N
            for i in range(N):
                if abs(defect[i]) > 0.0001:
                    flow_left = defect[i] * asym
                    flow_right = defect[i] * (1.0 - asym)
                    
                    next_defect[(i-1)%N] -= flow_left  
                    next_defect[(i+1)%N] -= flow_right 
            defect = next_defect
            
        magnitude = ["{:>4.2f}".format(abs(d)).replace('0.00', ' .. ') for d in defect]
        print(f"{asym:.2f}  | " + " ".join(magnitude))

if __name__ == "__main__":
    simulate_sweep()
