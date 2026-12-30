import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames.ExactIsomorphism
noncomputable section
namespace SteinbergRankThree.Copying
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology

variable {Ω : Lin} {ι κ I : Type} [Finite ι] [Finite κ] {Θ Ψ : Ω.Sub (Unit ⊕ Unit)} {M M' N N' : Ω.Sub Unit} {X Y Z : Ω.Sub ι}

variable (ι) in
def relPow (Θ : Ω.Sub (Unit ⊕ Unit)) : Ω.Sub (ι ⊕ ι) := inter fun i : ι => Θ.comap (.prod (.pull fun _ => i) (.pull fun _ => i))

@[simp] theorem rel_relPow {x y} : (relPow ι Θ).Rel x y ↔ ∀ i, Θ.Rel (fun _ => x i) fun _ => y i :=
  mem_inter.trans (forall_congr' fun _ => rel_comap_prod.trans (by simp))

def carry (Θ : Ω.Sub (Unit ⊕ Unit)) (X : Ω.Sub ι) : Ω.Sub ι := (relPow ι Θ).relImage X

theorem mem_carry {y} : y ∈ carry Θ X ↔ ∃ x ∈ X, ∀ i, Θ.Rel (fun _ => x i) fun _ => y i := by simp [carry]

theorem carry_unit (X : Ω.Sub Unit) : carry Θ X = Θ.relImage X := by
  ext; rw [mem_carry, mem_relImage]; exact exists_congr fun _ => and_congr_right' ⟨fun h => h (), fun h _ => h⟩

theorem carry_mem (C : Class Ω) (h : C Θ) (x : C X) : C (carry Θ X) := C.relImage (C.inter fun _ => C.comap h) x

theorem carry_mono (l : X ≤ Y) : carry Θ X ≤ carry Θ Y := relImage_mono le_rfl l

theorem carry_comp (X : Ω.Sub ι) : carry (Ψ.relComp Θ) X = carry Ψ (carry Θ X) := by
  ext z; simp only [mem_carry, rel_relComp]
  refine ⟨fun ⟨x, m, r⟩ => ?_, fun ⟨y, ⟨x, m, r⟩, s⟩ => ⟨x, m, fun i => ⟨_, r i, s i⟩⟩⟩
  choose y r s using r
  exact ⟨(y · ()), ⟨x, m, r⟩, s⟩

theorem rel_app (f : Mat ι κ) {x y : ι → Ω.M} (r : ∀ i, Θ.Rel (fun _ => x i) fun _ => y i) (k) :
    Θ.Rel (fun _ => f.app x k) fun _ => f.app y k := by
  let v (i) : Θ.group := ⟨_, r i⟩
  have e (s) := f.app_natural ((Pi.evalAddMonoidHom _ s).comp Θ.group.subtype) v k
  have : Sum.elim (fun _ => f.app x k) (fun _ => f.app y k) = (f.app v k).1 := funext fun | .inl s => e (.inl s) | .inr s => e (.inr s)
  rw [Lin.Sub.Rel, this]; exact (f.app v k).2

theorem carry_le_self [Tensor Ω] (u : ∀ y, Θ.Rel 0 y → y = 0) (i : Indep Θ Z) : carry Θ Z ≤ Z := fun y m => by
  obtain ⟨x, z, r⟩ := mem_carry.1 m
  have : (fun p => x p.2) ∈ (Θ.map .fst).tens Z := mem_tens.2 ⟨fun k => mem_map_fst.2 ⟨_, r k⟩, fun _ => z⟩
  rw [map_tens i] at this
  obtain ⟨v, m, e⟩ := Lin.Sub.mem_map.1 this
  obtain ⟨a, b⟩ := mem_tens.1 m
  convert b (.inr ()) using 2 with k
  have e : v (.inl (), k) = x k := by simpa using congrFun e ((), k)
  have s : Θ.Rel (fun _ => v (.inl (), k)) fun _ => v (.inr (), k) := mem_iff_rel.1 (a k)
  have := (r k).sub s
  rw [e, sub_self] at this
  exact sub_eq_zero.1 (congrFun (u _ this) ())

section
variable (h : GraphIso Θ ⊥ M ⊥ M')
include h

theorem iso_pow : GraphIso (relPow ι Θ) ⊥ (M.pow ι) ⊥ (M'.pow ι) := by
  obtain ⟨a, b, c⟩ := iso_iff.1 h
  simp only [iso_iff, mem_pow, a, b, rel_relPow]
  refine ⟨fun x => ⟨fun r => ?_, fun ⟨_, r⟩ i => ⟨_, r i⟩⟩, fun y => ⟨fun r => ?_, fun ⟨_, r⟩ i => ⟨_, r i⟩⟩, fun x y r => ?_⟩
  · choose y r using r; exact ⟨(y · ()), r⟩
  · choose y r using r; exact ⟨(y · ()), r⟩
  · simp only [funext_iff]; exact forall_congr' fun i => by simpa [funext_iff] using c _ _ (r i)

theorem carry_le : carry Θ X ≤ M'.pow ι := (iso_pow h).relImage_le

theorem carry_inf (X Y : Ω.Sub ι) : carry Θ (X ⊓ Y) = carry Θ X ⊓ carry Θ Y := (iso_pow h).relImage_inf bot_le Y

theorem carry_source : carry Θ (M.pow ι) = M'.pow ι := (iso_pow h).relImage_source

theorem carry_inf_source (X : Ω.Sub ι) : carry Θ (X ⊓ M.pow ι) = carry Θ X := by rw [carry_inf h, carry_source h, inf_eq_left.2 (carry_le h)]

theorem carry_symm (Y : Ω.Sub ι) : carry Θ (carry Θ.relSymm Y) = Y ⊓ M'.pow ι := by
  have : relPow ι Θ.relSymm = (relPow ι Θ).relSymm := rel_ext (by simp)
  simp [carry, this, (iso_pow h).relImage_relPreimage]

theorem eq_iff_of_rel {x y x' y' : ι → Ω.M} (r : ∀ i, Θ.Rel (fun _ => x i) fun _ => y i) (s : ∀ i, Θ.Rel (fun _ => x' i) fun _ => y' i) :
    x = x' ↔ y = y' := by simpa only [sub_eq_zero] using (iso_iff.1 (iso_pow h)).2.2 _ _ ((rel_relPow.2 r).sub (rel_relPow.2 s))

theorem carry_comap (f : Mat κ ι) (X : Ω.Sub ι) : carry Θ (X.comap f) = (carry Θ X).comap f ⊓ M'.pow κ := by
  refine le_antisymm (le_inf (fun y m => ?_) (carry_le h)) fun y ⟨m, n⟩ => ?_
  · obtain ⟨x, m, r⟩ := mem_carry.1 m
    exact Lin.Sub.mem_comap.2 (mem_carry.2 ⟨_, m, rel_app f r⟩)
  · obtain ⟨z, m, s⟩ := mem_carry.1 (Lin.Sub.mem_comap.1 m)
    obtain ⟨x, r⟩ := (iso_pow h).mem_target.1 n
    rw [rel_relPow] at r
    exact mem_carry.2 ⟨x, Lin.Sub.mem_comap.2 ((eq_iff_of_rel h s (rel_app f r)).2 rfl ▸ m), r⟩

theorem carry_map (f : Mat ι κ) (l : X ≤ M.pow ι) : carry Θ (X.map f) = (carry Θ X).map f := by
  ext z; simp only [mem_carry, Lin.Sub.mem_map]
  constructor
  · rintro ⟨_, ⟨x, m, rfl⟩, s⟩
    obtain ⟨y, r⟩ := (iso_pow h).mem_source.1 (l m)
    rw [rel_relPow] at r
    exact ⟨y, ⟨x, m, r⟩, (eq_iff_of_rel h (rel_app f r) s).1 rfl⟩
  · rintro ⟨y, ⟨x, m, r⟩, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, rel_app f r⟩

variable [Tensor Ω]

theorem rk_target : rk M' = rk M := by simpa using h.rk_sub.symm

theorem rk_carry (X : Ω.Sub ι) : rk (carry Θ X) = rk (X ⊓ M.pow ι) := by simp [carry, (iso_pow h).rk_relImage]

theorem dist_carry (X Y : Ω.Sub ι) : dist (carry Θ X) (carry Θ Y) = dist (X ⊓ M.pow ι) (Y ⊓ M.pow ι) := by
  rw [← carry_inf_source h X, ← carry_inf_source h Y]; exact (iso_pow h).dist_relImage ⟨bot_le, inf_le_right⟩ ⟨bot_le, inf_le_right⟩

theorem indep_target (i : Indep Θ Z) : Indep M' Z := h.target ▸ (Apart Z).map i

theorem carry_indep (i : Indep Θ Z) : carry Θ Z = Z ⊓ M'.pow ι := by
  refine le_antisymm (le_inf (carry_le_self (fun y r => by simpa using h.mem_slack.2 r) i) (carry_le h)) ?_
  rw [← carry_symm h]; exact carry_mono (carry_le_self (fun y r => by simpa using h.symm.mem_slack.2 r) ((Apart Z).relSymm i))

theorem iso_prod (k : GraphIso Ψ ⊥ N ⊥ N') (i : Indep Θ Ψ) : GraphIso (Ψ.relComp Θ) ⊥ (N ⊓ M) ⊥ (N' ⊓ M') := by
  have t {Θ Ψ : Ω.Sub (Unit ⊕ Unit)} {M M' N N'} (h : GraphIso Θ ⊥ M ⊥ M') (k : GraphIso Ψ ⊥ N ⊥ N') (i : Indep Θ Ψ) :
      (Ψ.relComp Θ).relImage ⊤ = N' ⊓ M' ∧ (Ψ.relComp Θ).relImage ⊥ = ⊥ := by
    rw [relImage_relComp, relImage_relComp, relImage_top, h.target, ← carry_unit, carry_indep k (indep_target h i).symm, h.relImage_kernel,
      k.relImage_kernel, Lin.Sub.pow_unit, inf_comm]; exact ⟨rfl, rfl⟩
  have a := t h k i
  have b := t k.symm h.symm ((Apart _).relSymm (Indep.symm ((Apart _).relSymm i)))
  rw [← relSymm_relComp, relImage_relSymm, relImage_relSymm, relPreimage_top, relPreimage_bot] at b
  rw [relImage_top, relImage_bot] at a
  exact ⟨b.1.trans (inf_comm ..), b.2, a.1, a.2⟩

end

variable [Tensor Ω]

theorem exists_iso_prod {Θ : I → Ω.Sub (Unit ⊕ Unit)} {M M' : I → Ω.Sub Unit} (h : ∀ i, GraphIso (Θ i) ⊥ (M i) ⊥ (M' i))
    (d : Pairwise fun i j => Indep (Θ i) (Θ j)) (s : Finset I) : ∃ Ψ, GraphIso Ψ ⊥ (s.inf M) ⊥ (s.inf M') ∧
      (∀ C : Class Ω, (∀ i ∈ s, C (Θ i)) → C Ψ) ∧
      ∀ i ∈ s, ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), (∀ j ≠ i, Indep (Θ j) X) → carry Ψ X = carry (Θ i) X ⊓ (s.inf M').pow ι := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨relOfMat 1, by simp [iso_iff], by simp, by simp⟩
  | insert a s n ih =>
    obtain ⟨Ψ, k, c, e⟩ := ih
    have ne {i} (m : i ∈ s) : i ≠ a := fun e => n (e ▸ m)
    refine ⟨(Θ a).relComp Ψ, by simpa using iso_prod k (h a) (c (Apart _) fun i m => d (ne m)),
      fun C m => C.relComp (m a (by simp)) (c C fun i j => m i (by simp [j])), fun i m ι _ X x => ?_⟩
    have p : (M' a ⊓ s.inf M').pow ι = (s.inf M').pow ι ⊓ (M' a).pow ι := by ext; simp only [mem_pow, Lin.Sub.mem_inf, forall_and, and_comm]
    rw [carry_comp, Finset.inf_insert, p]
    obtain rfl | m := Finset.mem_insert.1 m
    · rw [carry_indep k (c (Apart _) fun j m => x j (ne m)), carry_inf (h i),
        carry_indep (h i) (Indep.symm ((Apart _).pow (indep_target k (c (Apart _) fun j m => d (ne m)))))]
    · rw [carry_indep (h a) (Indep.symm (carry_mem (Apart _) (c (Apart _) fun j m => d (ne m)) (x a (ne m).symm).symm)), e i m ι X x, inf_assoc]

def miss (Θ : Ω.Sub (Unit ⊕ Unit)) (X Y : Ω.Sub ι) : ℝ := dist (carry Θ X) (Y ⊓ (Θ.map .snd).pow ι) / rk (Θ.map .snd)

theorem miss_nonneg : 0 ≤ miss Θ X Y := div_nonneg dist_nonneg (rk_nonneg _)

theorem dist_inf_right_le (X Y Z : Ω.Sub ι) : dist (X ⊓ Z) (Y ⊓ Z) ≤ dist X Y := by simpa using dist_inf_inf X Z Y Z

variable (h : GraphIso Θ ⊥ M ⊥ M')
include h

theorem miss_eq (X Y : Ω.Sub ι) : miss Θ X Y = dist (carry Θ X) (Y ⊓ M'.pow ι) / rk M' := by rw [miss, h.target]

theorem miss_eq_zero (n : M' ≠ ⊥) : miss Θ X Y = 0 ↔ carry Θ X = Y ⊓ M'.pow ι := by simp [miss_eq h, n]

theorem miss_indep (i : Indep Θ Z) : miss Θ Z Z = 0 := by simp [miss_eq h, carry_indep h i]

theorem miss_inf (X Y X' Y' : Ω.Sub ι) : miss Θ (X ⊓ X') (Y ⊓ Y') ≤ miss Θ X Y + miss Θ X' Y' := by
  simp only [miss_eq h, ← add_div, carry_inf h]
  rw [inf_inf_distrib_right Y]; exact div_le_div_of_nonneg_right (dist_inf_inf ..) (rk_nonneg _)

theorem miss_comap (f : Mat κ ι) (X Y : Ω.Sub ι) : miss Θ (X.comap f) (Y.comap f) ≤ miss Θ X Y := by
  rw [miss_eq h, miss_eq h, carry_comap h, comap_inf_pow Y]
  exact div_le_div_of_nonneg_right ((dist_inf_right_le ..).trans (dist_comap_le ..)) (rk_nonneg _)

theorem miss_map {f : Mat ι κ} (x : (X ⊓ M.pow ι).map f = X.map f ⊓ M.pow κ) (y : (Y ⊓ M'.pow ι).map f = Y.map f ⊓ M'.pow κ) :
    miss Θ (X.map f) (Y.map f) ≤ miss Θ X Y := by
  rw [miss_eq h, miss_eq h, ← carry_inf_source h, ← x, ← y, carry_map h f inf_le_right, carry_inf_source h]
  exact div_le_div_of_nonneg_right (dist_map_le ..) (rk_nonneg _)

theorem miss_le (X Y X' Y' : Ω.Sub ι) :
    miss Θ X Y ≤ dist (X ⊓ M.pow ι) (X' ⊓ M.pow ι) / rk M + miss Θ X' Y' + dist (Y ⊓ M'.pow ι) (Y' ⊓ M'.pow ι) / rk M' := by
  simp only [miss_eq h, ← dist_carry h, ← rk_target h, ← add_div, dist_comm (Y ⊓ _)]
  exact div_le_div_of_nonneg_right (dist_triangle4 ..) (rk_nonneg _)

theorem abs_le_miss (X Y : Ω.Sub ι) : |rk (X ⊓ M.pow ι) / rk M - rk (Y ⊓ M'.pow ι) / rk M'| ≤ miss Θ X Y := by
  rw [miss_eq h, ← rk_target h, ← sub_div, abs_div, abs_of_nonneg (rk_nonneg _), ← rk_carry h]
  exact div_le_div_of_nonneg_right (abs_rk_sub_le ..) (rk_nonneg _)

end SteinbergRankThree.Copying
