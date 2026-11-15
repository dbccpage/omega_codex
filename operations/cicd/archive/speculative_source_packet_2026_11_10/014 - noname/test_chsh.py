import math

def get_dominant_eigenvector(n, iters=1000):
    # Initialize uniform-ish vector
    v = [1.0 if i%2==0 else -1.0 for i in range(n)]
    
    # Adjacency matrix is 1 at neighbors, twisted at boundary
    for _ in range(iters):
        v_next = [0.0] * n
        for i in range(n):
            left = (i - 1) % n
            right = (i + 1) % n
            
            val_left = v[left]
            val_right = v[right]
            
            # twist boundary
            if i == 0:
                val_left = -v[n-1]
            if left == 0 and i == n-1:
                pass # wait, the twist is between n-1 and 0.
                
        # Actually let's just do it directly:
        v_next = [0.0]*n
        for i in range(n):
            # standard
            if i > 0:
                v_next[i] += v[i-1]
                v_next[i-1] += v[i]
        # defect
        v_next[0] -= v[n-1]
        v_next[n-1] -= v[0]
        
        # normalize
        norm = math.sqrt(sum(x*x for x in v_next))
        v = [x/norm for x in v_next]
        
    return v

def correlation_l1_derived(n, a_angle, b_angle):
    # Macroscopic angle down to discrete nodes
    delta_angle = abs(a_angle - b_angle)
    delta_j = int(round(n * delta_angle / (2 * math.pi)))
    
    v = get_dominant_eigenvector(n, iters=2000)
    
    corr = 0.0
    for k in range(n):
        target = (k + delta_j) % n
        sign = 1.0
        # If the path from k to target crosses the n-1 -> 0 boundary, flip sign!
        if k + delta_j >= n:
            sign = -1.0
            
        corr += v[k] * sign * v[target]
        
    return corr

a1, a2 = 0.0, math.pi / 2
b1, b2 = math.pi / 4, -math.pi / 4

n = 501
E11 = correlation_l1_derived(n, a1, b1)
E12 = correlation_l1_derived(n, a1, b2)
E21 = correlation_l1_derived(n, a2, b1)
E22 = correlation_l1_derived(n, a2, b2)

S = abs(E11 - E12 + E21 + E22)
print(f"E11: {E11}")
print(f"E12: {E12}")
print(f"E21: {E21}")
print(f"E22: {E22}")
print(f"S: {S}")
