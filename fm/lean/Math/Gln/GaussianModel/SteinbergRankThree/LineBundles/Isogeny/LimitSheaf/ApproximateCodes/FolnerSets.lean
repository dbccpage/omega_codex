import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Torus
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function Finset
open scoped UpperHalfPlane Pointwise
variable {ι Ω G : Type} [AddCommGroup G] [DecidableEq G] {τ : Bool → ℍ} {ν : ℕ} {P : Submodule ℚ ℂ}

theorem exists_folner {S : AddSubgroup G} {T D : Finset G} (t : T.Nonempty) (h : ∀ x ∈ D, x ∈ S) {q : ℝ} (l : 1 < q) :
    ∃ B : Finset G, B.Nonempty ∧ (∀ x ∈ B, x ∈ S) ∧ #(T + (B + D)) ≤ q * #(T + B) := by
  let B (n : ℕ) := univ.image fun e : D → Fin (n + 1) => ∑ j, (e j).1 • j.1
  have ne n : (B n).Nonempty := univ_nonempty.image _
  have step n : B n + D ⊆ B (n + 1) := add_subset_iff.2 <| forall_mem_image.2 fun e _ x m =>
    mem_image.2 ⟨fun j => ⟨e j + if j = ⟨x, m⟩ then 1 else 0, by split <;> omega⟩, mem_univ _, by
      simp only [add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true, one_smul]⟩
  by_contra! c
  have grow n : q ^ n ≤ #(T + B n) := by
    induction n with
    | zero => simpa only [pow_zero, Nat.one_le_cast, one_le_card] using t.add (ne 0)
    | succ n i =>
      grw [pow_succ', i, ← step]
      exact (c _ (ne n) (forall_mem_image.2 fun e _ => sum_mem fun j _ => nsmul_mem (h _ j.2) _)).le
  have p := one_pos.trans l
  obtain ⟨n, k⟩ := ((((tendsto_pow_const_div_const_pow_of_one_lt #D l).comp (Filter.tendsto_add_atTop_nat 1)).const_mul (#T * q)).eventually_lt_const
    (u := 1) (by simp)).exists
  have : (#(T + B n) : ℝ) ≤ #T * (n + 1 : ℕ) ^ #D := mod_cast card_add_le.trans (Nat.mul_le_mul_left _ (card_image_le.trans (by simp)))
  rw [comp_apply, ← mul_div_assoc, div_lt_one (by positivity), pow_succ] at k
  nlinarith [grow n]

theorem exists_reps [AddCommGroup Ω] [Fintype Ω] {H : Ω →+ G} (i : Injective H) (f : G → ℝ) (A : Finset G) (h : ∀ x ∈ A, ∀ ω, x + H ω ∈ A) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ ω, x + H ω ∈ B → ω = 0) ∧ (∀ z ∈ A, ∃ x ∈ B, ∃ ω, x + H ω = z) ∧ Fintype.card Ω * ∑ x ∈ B, f x ≤ ∑ x ∈ A, f x := by
  induction A using Finset.strongInduction with | H A ih
  obtain rfl | ne := A.eq_empty_or_nonempty
  · simp
  obtain ⟨x, m, best⟩ := A.exists_min_image f ne
  let O := univ.image (x + H ·)
  have sub : O ⊆ A := image_subset_iff.2 fun ω _ => h x m ω
  have mem ω : x + H ω ∈ O := mem_image_of_mem _ (mem_univ ω)
  have self : x ∈ O := by simpa using mem 0
  have back {z ω} (k : z + H ω ∈ O) : z ∈ O := by
    obtain ⟨a, -, e⟩ := mem_image.1 k
    simpa [← add_sub_assoc, e] using mem (a - ω)
  obtain ⟨B, s, u, c, l⟩ := ih _ (sdiff_ssubset sub ⟨x, self⟩) fun z k ω => mem_sdiff.2 ⟨h z (mem_sdiff.1 k).1 ω, mt back (mem_sdiff.1 k).2⟩
  have out {z} (k : z ∈ B) := (mem_sdiff.1 (s k)).2
  refine ⟨insert x B, insert_subset m (s.trans sdiff_subset), ?_, fun z k => ?_, ?_⟩
  · simp only [mem_insert]
    rintro z (rfl | k) ω (e | e)
    exacts [i (by simpa using e), (out e (mem ω)).elim, (out k (back (e ▸ self))).elim, u z k ω e]
  · by_cases o : z ∈ O
    · exact ⟨x, mem_insert_self .., by simpa [O] using o⟩
    · exact (c z (mem_sdiff.2 ⟨k, o⟩)).imp fun _ => .imp_left mem_insert_of_mem
  · have := O.card_nsmul_le_sum f (f x) fun z k => best z (sub k)
    rw [card_image_of_injective _ fun _ _ e => i (add_left_cancel e), card_univ, nsmul_eq_mul] at this
    rw [sum_insert (out · self), ← sum_sdiff sub]; linarith

variable (ι τ ν P) in
structure Window where
  (A Φ : Finset (Torus ι τ))
  nonempty : A.Nonempty
  subset : A ⊆ Φ
  torsion {x t} : x ∈ A → ν • t = 0 → x + t ∈ A
  lies {x} : x ∈ Φ → Over P x.lift

def Window.gap (w : Window ι τ ν P) : ℝ := 1 - #w.A / #w.Φ

def Window.Holds (w : Window ι τ ν P) (o : Bool → ι → ℂ) : Prop := ∀ x ∈ w.A, x + pt τ ((ν : ℂ)⁻¹ • o) ∈ w.Φ

instance (w : Window ι τ ν P) : Nonempty w.A := w.nonempty.to_subtype

theorem div_mem {y : ℂ} (h : y ∈ P) : y / ν ∈ P := by simpa [Rat.smul_def, div_eq_inv_mul] using P.smul_mem (ν : ℚ)⁻¹ h

variable [NeZero ν] [Fintype ι]

theorem exists_window (per : ∀ f p, period (τ f) p ∈ P) {O : Finset (Bool → ι → ℂ)} (h : ∀ o ∈ O, Over P o) {ε : ℝ} (p : 0 < ε) :
    ∃ w : Window ι τ ν P, w.gap ≤ ε ∧ ∀ o ∈ O, w.Holds o := by
  classical
  have nz := NeZero.ne (ν : ℂ)
  let S := (AddSubgroup.pi .univ fun _ : Bool => .pi .univ fun _ : ι => P.toAddSubgroup).map (pt τ)
  have mem {x} (k : Over P x) : pt τ x ∈ S := ⟨x, fun f _ i _ => k f i, rfl⟩
  have tor {t : Torus ι τ} (k : ν • t = 0) : ∃ u : Bool → ι → Fin ν × Fin ν, (pt τ fun f i => spot (τ f) 0 (u f i)) = t := by
    rw [← pt_lift t, ← map_nsmul, pt_eq_zero] at k
    choose a e using k
    have (n : ℤ) : ∃ (m : ℤ) (u : Fin ν), (m * ν + u.1 : ℂ) = n := ⟨_, _, mod_cast (Int.divModEquiv ν).symm_apply_apply n⟩
    choose m u k using this
    refine ⟨fun f i => (u (a f i).1, u (a f i).2), (same_iff.1 fun f i => ⟨(m (a f i).1, m (a f i).2), mul_left_cancel₀ nz ?_⟩).symm.trans (pt_lift t)⟩
    have e : period (τ f) (a f i) = ν * t.lift f i := by simpa using e f i
    simp only [mul_sub, mul_spot, ← e, smallPeriod, period_apply, Int.cast_natCast]
    linear_combination k (a f i).1 + k (a f i).2 * τ f
  obtain ⟨T, t⟩ := ((Set.finite_range _).subset fun _ => tor : {t : Torus ι τ | ν • t = 0}.Finite).exists_finset
  have ne : T.Nonempty := ⟨0, by simp [t]⟩
  let D := insert 0 (O.image fun o => pt τ ((ν : ℂ)⁻¹ • o))
  have d : ∀ x ∈ D, x ∈ S := (forall_mem_insert ..).2 ⟨zero_mem _, forall_mem_image.2 fun o m => mem fun f i => by
    simpa [div_eq_inv_mul] using div_mem (h o m f i)⟩
  obtain ⟨B, b, s, l⟩ := exists_folner ne d (lt_add_of_pos_right 1 p)
  rw [← add_assoc] at l
  have sub : T + B ⊆ T + B + D := subset_add_left _ (mem_insert_self ..)
  refine ⟨⟨T + B, T + B + D, ne.add b, sub, fun {x u} m k => ?_, fun {x} m => ?_⟩, ?_, fun o m x k => add_mem_add k (mem_insert_of_mem (mem_image_of_mem _ m))⟩
  · obtain ⟨y, a, z, c, rfl⟩ := mem_add.1 m
    exact add_right_comm y z u ▸ add_mem_add ((t _).2 (by simpa [k] using (t _).1 a)) c
  · obtain ⟨y, k, e⟩ : x ∈ S := by
      simp only [mem_add] at m
      obtain ⟨_, ⟨y, a, z, c, rfl⟩, u, k, rfl⟩ := m
      obtain ⟨v, rfl⟩ := tor ((t _).1 a)
      exact add_mem (add_mem (mem fun f i => div_mem (add_mem (zero_mem _) (per ..))) (s z c)) (d u k)
    intro f i
    obtain ⟨p, e⟩ := same_iff.2 ((pt_lift x).trans e.symm) f i
    exact (P.sub_mem_iff_left (k f trivial i trivial)).1 (e ▸ per f p)
  · have : (#(T + B) : ℝ) ≤ #(T + B + D) := by gcongr
    rw [Window.gap, sub_le_comm, le_div_iff₀ (mod_cast ((ne.add b).mono sub).card_pos)]
    dsimp only; nlinarith
