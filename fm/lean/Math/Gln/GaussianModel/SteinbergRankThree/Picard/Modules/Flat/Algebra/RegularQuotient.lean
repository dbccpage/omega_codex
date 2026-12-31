import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.NegligibleRank
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.KoszulMcCoy

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Lin.Sub Maass Filter Finset

noncomputable section

variable {Ω : Lin} {h l J : ℕ} {μ : ℕ → ℝ} {c : Fin J} {k k₀ : Fin J → ℕ} {a : ℕ} {y : UltrafilterGermRing Ω}

abbrev Deg.down (c : Fin J) (e : Deg J) : Deg J := (e.1, e.2 - Pi.single c 1)

variable (Ω J) in
@[ext] structure Elements where
  (T B : Deg J → AddSubgroup (UltrafilterGermRing Ω))

@[simps] def Elements.cut (M : Elements Ω J) (c : Fin J) (x : ℕ → UltrafilterGermRing Ω) : Elements Ω J :=
  ⟨M.T, fun e => (M.T (e.down c)).map (.mulLeft (x (e.2 c - 1))) ⊔ M.B e⟩

@[simps] def Pieces.cut (X : Pieces Ω J) (c : Fin J) (x : ℕ → Ω.Map Unit Unit) : Pieces Ω J :=
  ⟨X.top, fun e => (x (e.2 c - 1)).image (X.top (e.down c)) ⊔ X.bot e⟩

def Ops.comb (o : Ops Ω h l J) (c : Fin J) (s d : ℕ) : Ω.Map Unit Unit := ∑ j : Fin l, (s : ℤ) ^ j.1 • o.leaf c d j

variable (o : ℕ → Ops Ω h l J)

def own (a : ℕ) (i : Fin h) : UltrafilterGermRing Ω := el fun n => (o n).own a i

def leaf (c : Fin J) (d : ℕ) (j : Fin l) : UltrafilterGermRing Ω := el fun n => (o n).leaf c d j

def comb (c : Fin J) (s : ℕ → ℕ) (d : ℕ) : UltrafilterGermRing Ω := el fun n => (o n).comb c (s n) d

def scalar (s : ℕ → ℤ) : UltrafilterGermRing Ω := el fun n => s n

theorem scalar_comm (s) (y : UltrafilterGermRing Ω) : Commute (scalar s) y :=
  let ⟨y, e⟩ := ultraproduct_el_surjective y; e ▸ (Commute.pi fun n => Int.cast_commute (s n) (y n)).map el

theorem comb_eq (c s d) : comb o c s d = ∑ j : Fin l, scalar (s · ^ j.1) * leaf o c d j := by
  simp only [comb, scalar, leaf, ← map_mul, ← map_sum, sum_fn, Ops.comb, zsmul_eq_mul]; rfl

theorem commute_comb {d} (e : ∀ j, Commute y (leaf o c d j)) (s) : Commute y (comb o c s d) :=
  comb_eq o .. ▸ .sum_right _ _ _ fun j _ => (scalar_comm ..).symm.mul_right (e j)

theorem commute_own_comb (a i c s d) : Commute (own o a i) (comb o c s d) :=
  commute_comb o (fun j => Commute.map (funext fun n => Lin.Map.ext ((o n).netAction_comm a i c d j)) _) s

theorem image_intCast (s : ℤ) (X : Ω.Sub Unit) : (s : Ω.Map Unit Unit).image X ≤ X :=
  Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (zsmul_one (R := Ω.Map Unit Unit) s ▸ zsmul_mem m s)

structure Elements.Regular (M : Elements Ω J) (k₀ : Fin J → ℕ) : Prop where
  own {k : Fin J → ℕ} : k₀ ≤ k → IsNet (own o) (M.T ⟨·, k⟩) (M.B ⟨·, k⟩) ∧ Resolves (own o) (M.T ⟨·, k⟩) (M.B ⟨·, k⟩)
  leaf {a : ℕ} {k : Fin J → ℕ} (c : Fin J) : a ≤ h → k₀ ≤ k → letI e (d) : Deg J := (a, k + Pi.single c d)
    IsNet (fun d => leaf o c (k c + d)) (fun d => M.T (e d)) (fun d => M.B (e d)) ∧
      Resolves (fun d => leaf o c (k c + d)) (fun d => M.T (e d)) fun d => M.B (e d)

variable [Tensor Ω] {o} {X : ℕ → Pieces Ω J}

def graded (μ : ℕ → ℝ) (X : ℕ → Pieces Ω J) : Elements Ω J := ⟨fun e => exactlyInSubgroup fun n => (X n).top e, fun e => nearlyInSubgroup μ fun n => (X n).bot e⟩

namespace Elements.Regular

variable (r : (graded μ X).Regular o k₀) (s : ℕ → ℕ)

include r

theorem comb_top (c) (b : a ≤ h) (lo : k₀ ≤ k) (m : y ∈ (graded μ X).T (a, k)) : comb o c s (k c) * y ∈ (graded μ X).T (a, k + Pi.single c 1) := by
  simp only [comb_eq, sum_mul, mul_assoc]
  exact sum_mem fun j _ => el_mul_mem_tops (.of_forall fun _ => image_intCast ..) ((r.leaf c b lo).1.top (a := 0) j j.pos (by simpa))

theorem comb_bot (c) (b : a ≤ h) (lo : k₀ ≤ k) (m : y ∈ (graded μ X).B (a, k)) : comb o c s (k c) * y ∈ (graded μ X).B (a, k + Pi.single c 1) := by
  simp only [comb_eq, sum_mul, mul_assoc]
  exact sum_mem fun j _ => el_mul_mem_bots (.of_forall fun _ => image_intCast ..) ((r.leaf c b lo).1.bot (a := 0) j j.pos (by simpa))

theorem leaf_comb (c c' j) (b : a ≤ h) (lo : k₀ ≤ k) (m : y ∈ (graded μ X).T (a, k)) :
    Flat.leaf o c' ((k + Pi.single c 1 : Fin J → ℕ) c') j * (comb o c s (k c) * y) =
      comb o c s ((k + Pi.single c' 1 : Fin J → ℕ) c) * (Flat.leaf o c' (k c') j * y) := by
  obtain rfl | ne := eq_or_ne c' c
  · simp only [comb_eq, sum_mul, mul_sum, mul_assoc, Pi.add_apply, Pi.single_eq_same]
    exact sum_congr rfl fun i _ => ((scalar_comm ..).symm.left_comm _).trans (congrArg _ ((r.leaf c' b lo).1.comm (a := 0) j i (by simpa)))
  simp only [Pi.add_apply, Pi.single_eq_of_ne ne, Pi.single_eq_of_ne' ne]
  exact (commute_comb o (fun i => Commute.map (funext fun n => Lin.Map.ext fun _ => (o n).leaf_comm _ j _ i _ ne) _) s).left_comm _

end Elements.Regular

def Elements.Injective (M : Elements Ω J) (h : ℕ) (k₀ : Fin J → ℕ) (c : Fin J) (x : ℕ → UltrafilterGermRing Ω) : Prop :=
  ∀ a ≤ h, ∀ k ≥ k₀, ∀ y ∈ M.T (a, k), x (k c) * y ∈ M.B (a, k + Pi.single c 1) → y ∈ M.B (a, k)

theorem exists_below (l : k₀ + Pi.single c 1 ≤ k) : ∃ k' ≥ k₀, k' + Pi.single c 1 = k :=
  ⟨_, le_tsub_of_add_le_right l, tsub_add_cancel_of_le (le_of_add_le_right l)⟩

theorem Elements.Regular.cut (r : (graded μ X).Regular o k₀) {s} (inj : (graded μ X).Injective h k₀ c (comb o c s)) :
    ((graded μ X).cut c (comb o c s)).Regular o (k₀ + Pi.single c 1) := by
  have good {a k} (b : a ≤ h) (lo : k₀ ≤ k) (y m) := And.intro (r.comb_top s c b lo m) (Iff.intro (inj a b k lo y m) (r.comb_bot s c b lo))
  refine ⟨fun hi => ?_, fun {a _} c' b hi => ?_⟩ <;> obtain ⟨k, lo, rfl⟩ := exists_below hi
  · obtain ⟨n, x⟩ := r.own lo
    obtain ⟨n', x'⟩ := r.own (k := k + Pi.single c 1) (le_add_right lo)
    have e (a i y) (_ : y ∈ (graded μ X).T (a, k)) := (commute_own_comb o a i c s (k c)).left_comm y
    simpa [Deg.down] using And.intro (n.cut (x := fun _ => _) n' e) (x.cut (x := fun _ => _) n n' e x' fun _ b => good b lo)
  obtain ⟨n, x⟩ := r.leaf c' b lo
  obtain ⟨n', x'⟩ := r.leaf (k := k + Pi.single c 1) c' b (le_add_right lo)
  let z (d) := comb o c s ((k + Pi.single c' d : Fin J → ℕ) c)
  have e (d j y) (m : y ∈ (graded μ X).T (a, k + Pi.single c' d)) :
      Flat.leaf o c' ((k + Pi.single c 1 : Fin J → ℕ) c' + d) j * (z d * y) = z (d + 1) * (Flat.leaf o c' (k c' + d) j * y) := by
    simpa [z, Pi.single_add, add_right_comm _ d, ← add_assoc] using r.leaf_comb s c c' j b (le_add_right lo) m
  simpa [z, Deg.down, add_right_comm _ (Pi.single c 1)] using And.intro (n.cut n' e)
    (x.cut n n' e x' fun d _ => by simpa only [add_right_comm _ (Pi.single c 1)] using good (k := k + Pi.single c' d) b (le_add_right lo))

variable [Complete Ω] [IsRich Ω]

theorem graded_cut (s : ℕ → ℕ) : (graded μ fun n => (X n).cut c ((o n).comb c (s n))) = (graded μ X).cut c (comb o c s) :=
  Elements.ext rfl (funext fun _ => bots_image_sup_eq)

theorem almost_exact_iff {t : ℕ → ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → ℕ → Ω.Sub Unit} (p : ∀ᶠ n in hyperfilter ℕ, 0 < μ n) :
    (Almost μ fun n => Exact (t n) (N n) (Z n)) ↔ Resolves (fun a i => el (t · a i)) (fun a => exactlyInSubgroup (N · a)) fun a => nearlyInSubgroup μ (Z · a) := by
  have e (n) : defect (t n) (N n) (Z n) = kernelImageRank (kosMatrix (t n)) (kosMatrix (t n)) ((1 : ℕ → _) n) (N n #·) (Z n #·) (N n #·) (Z n #·) := by
    rw [kernelImageRank, show Lin.Map.right _ ((1 : ℕ → Ω.Map Unit Unit) n) = 1 by ext; simp, Lin.Map.image_one]; rfl
  have m (I J) : (el fun n => kosMatrix (t n) I J) = kosMatrix (fun a i => el (t · a i)) I J := by
    rw [← map_kosMatrix]; exact congrArg _ (funext fun n => (map_kosMatrix (fun a i => (t · a i)) (Pi.evalRingHom _ n) I J).symm)
  change Almost μ (fun n ε => Exact (t n) (N n) (Z n) ε) ↔ _
  simp only [exact_iff, almost_iff p, e, tiny_kernelImageRank, m, sum_kosMatrix, el.map_one, one_mul, Resolves]

omit [Complete Ω] [IsRich Ω] in
theorem isNet_own_graded {D} (x : ∀ᶠ n in hyperfilter ℕ, (o n).Acts (X n) D) (b : ∀ c, k c ≤ D) :
    IsNet (own o) ((graded μ X).T ⟨·, k⟩) ((graded μ X).B ⟨·, k⟩) where
  top i l := el_mul_mem_tops (x.mono fun _ x => (x.own i l b).1)
  bot i l := el_mul_mem_bots (x.mono fun _ x => (x.own i l b).2)
  comm i j := by simp only [own, ← mul_assoc, ← map_mul]; exact el_mul_eq_of_mem_tops (x.mono fun _ x _ => x.netAction_comm i j)

theorem Standard.regular (x : Standard o X μ) : (graded μ X).Regular o 0 where
  own {k} _ := ⟨isNet_own_graded (x.acts (univ.sup k)) fun c => le_sup (mem_univ c), (almost_exact_iff x.pos).1 (x.own k)⟩
  leaf {a k} c b _ := by
    have m (d j) : ∀ᶠ n in hyperfilter ℕ, (X n).Maps ((o n).leaf c (k c + d) j) (a, k + Pi.single c d) (a, k + Pi.single c (d + 1)) := by
      obtain ⟨D, l⟩ := Finite.exists_le (k + Pi.single c d)
      filter_upwards [x.acts (D + 1)] with n x
      simpa [Pi.single_add, add_assoc] using x.leaf j b (fun c => (l c).trans D.le_succ) (Nat.lt_succ_of_le (l c))
    refine ⟨⟨fun j _ => el_mul_mem_tops ((m _ j).mono fun _ => (·.1)), fun j _ => el_mul_mem_bots ((m _ j).mono fun _ => (·.2)), fun i j => ?_⟩,
      (almost_exact_iff x.pos).1 (x.leaf k c b)⟩
    simp only [Flat.leaf, ← mul_assoc, ← map_mul]
    exact el_mul_eq_of_mem_tops ((x.acts 0).mono fun _ x _ m => by simpa [add_assoc] using x.leaf_comm c i j m)

end

end SteinbergRankThree.Picard.Modules.Flat
