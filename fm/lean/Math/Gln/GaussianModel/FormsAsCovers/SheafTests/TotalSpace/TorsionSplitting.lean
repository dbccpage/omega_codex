import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.InfiniteMassComplexes

noncomputable section

namespace FormsAsCovers.Tests
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods

def Sheaves.Formal.IsComplete {P : Type} {T : Sheaves P} {z : P → ℝ} (O : T.Formal z) : Prop := ∀ ⦃A Ω : P → ℝ⦄ ⦃c : ℕ⦄, T.Eff A → A ≠ 0 → T.Eff Ω → Below z Ω →
  A ⊓ Ω ∈ T.Div → T.Eff ((A ⊓ Ω - (c : ℝ) • z) ⊔ 0) → (∀ p, 0 < z p → min (A p) (Ω p) ≤ c * z p) →
    ∃ F : T.Formal Ω, F.In (T.LiesOn A) ∧ F.In (T.LiesOn z) ∧ F.cone z = T.cone A (O.cone z) ∧
      ∀ (ι : Type) [Fintype ι] (G : ι → P → ℝ), (∀ i, T.Eff (G i)) → ∑ i, G i = A → F.Splits z G

theorem Sheaves.Formal.Splits.congr {P ι : Type} {T : Sheaves P} {z Ω : P → ℝ} {G : ι → P → ℝ} {F F' : T.Formal Ω} (s : F.Splits z G)
    (e : ∀ D, T.Eff D → Below D Ω → F.cone D = F'.cone D) : F'.Splits z G := by
  cases s with
  | of i a b c =>
    exact .of i (fun _ x y => e _ x y ▸ a x y) (fun _ x y => e _ x y ▸ b x y) fun l => (c l).imp fun _ h => ⟨h.1, fun _ x y => e _ x y ▸ h.2 _ x y⟩
  | ext t a b => exact .ext (fun _ x y => e _ x y ▸ t _ x y) a b

namespace Cox
set_option backward.isDefEq.respectTransparency false
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} [Module ℝ G] {R : Type} [Ring R] [BigLength R] {y w : Form 𝒜} {X : 𝔸.Large R} {E : Big 𝔸 R}

namespace Big
set_option linter.unusedSectionVars false

def Has (Q : 𝔸.Large R → Prop) (E : Big 𝔸 R) : Prop := ∀ X, mk X = E → Q X

theorem has_mk {Q} (q : IsTriClass Q) (h : Q X) : (mk X).Has Q := fun _ e => q.iso (mk_eq.1 e).some.symm h

theorem Has.cone {Q} (q : IsTriClass Q) (tw : ∀ X g, Q X → Q ((𝔸.twist R g).obj X)) (h : E.Has Q) (y) : (E.cone y).Has Q := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  exact has_mk q (tw _ _ (q.ext₃ (Descent.ext_cone _) (h _ rfl) (tw _ _ (h _ rfl))))

theorem has_nil (E : Big 𝔸 R) (y) : (E.cone y).Has (Nil y) := by
  obtain ⟨X, rfl⟩ := E.exists_mk
  exact has_mk (nilClass y) (nil_iff.2 ⟨2, kills_twist_obj.2 ((sq y).symm ▸ Mods.kills_cone _ X)⟩)

theorem exists_of_kills (k : Kills y (𝟙 X)) {M} (e : of M = (mk X).cone y) : ∃ M, of M = mk X := by
  have z (E : Big 𝔸 R) : E.twist 0 = E := by obtain ⟨X, rfl⟩ := E.exists_mk; exact mk_eq.2 ⟨(𝔸.twistZero R).app X⟩
  replace e := congrArg (twist y.g) e
  rw [cone_mk, twist_twist, add_neg_cancel, z, ← of_twist] at e
  have t := Descent.tri_cone (X.times y.cen y.g)
  have le (a j) : ((𝔸.twist R y.g).obj X).hl a j ≤ (M.twist y.g).out.obj.hl a j := by
    rw [cohomologyLength_congr₂ (mk_eq.1 e).some, cohomologyLength_eq_hrank_add t, show hrank (X.times y.cen y.g) a j = 0 by rw [kills_id.1 k]; simp, zero_add]
    exact le_self_add.trans (cohomologyLength_eq_hrank_add (isTri_of_mem (Pretriangulated.rot_of_distTriang _ t.choose_spec)) a j).ge
  have fin : isFin _ ((𝔸.twist R y.g).obj X) :=
    lt_of_le_of_lt ((esize_eq_esum_first _).trans_le ((finiteSupportSum_mono fun j => Finset.sum_le_sum fun _ _ => le _ j).trans (esize_eq_esum_first _).ge)) (M.twist y.g).out.property
  refine ⟨(ob ⟨_, fin⟩).twist (-y.g), ?_⟩
  rw [of_twist, of_isoClass]
  change ((mk X).twist y.g).twist _ = _
  rw [twist_twist, neg_add_cancel, z]

end Big
open Big

variable [NeZero r] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) [Algebra ℚ R] {g a b : G}

omit [NeZero r] [Algebra ℚ R] in
theorem nil_mono (p : 0 ≤ K.ord a) (q : 0 ≤ K.ord b) (c : ℝ) (l : ∀ p, K.ord a p ≤ c * K.ord b p) (h : Nil (K.form a) X) : Nil (K.form b) X := by
  obtain ⟨n, k⟩ := nil_iff.1 h
  refine nil_of_pow (n := ⌈c⌉₊) (nil_iff.2 ⟨n, k.of_dvd (pow_dvd_pow_of_dvd (Dvd.intro _ ((K.form_sub p fun x => ?_).trans (K.form_smul q _))) n)⟩)
  rw [map_smul]
  exact (l x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (q x))

omit [NeZero r] [Algebra ℚ R] in
theorem nil_inf (p : 0 ≤ K.ord a) (q : 0 ≤ K.ord b) (e : K.ord g = K.ord a ⊓ K.ord b) (h : Nil (K.form a) X) (k : Nil (K.form b) X) : Nil (K.form g) X := by
  obtain ⟨⟨i, h⟩, j, k⟩ := And.intro (nil_iff.1 h) (nil_iff.1 k)
  replace h := h.of_dvd (pow_dvd_pow _ (i.le_add_right j))
  replace k := k.of_dvd (pow_dvd_pow _ (j.le_add_left i))
  have pos := (le_inf p q).trans e.ge
  have x := e.trans_le inf_le_left
  have y := e.trans_le inf_le_right
  rw [← K.form_sub pos x, mul_pow, ← K.form_smul (g := a - g) (by simpa)] at h
  rw [← K.form_sub pos y, mul_pow, ← K.form_smul (g := b - g) (by simpa)] at k
  refine nil_iff.2 ⟨_, (pow_add (K.form g) (i + j) (i + j)).symm ▸ kills_sq (K.noZero (funext fun s => ?_)) h k⟩
  simp only [map_smul, map_sub, e, Pi.inf_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← mul_min_of_nonneg _ _ (by positivity), min_sub_sub_right]; simp

theorem isComplete {z} (ez : (K.sheaves reg R).Eff z) {O : (K.sheaves reg R).Formal z} (cones : K.HasCones reg O E)
    (avoids : ∀ w, K.ord w ⊓ z = 0 → E.Has (Avoids (K.form w))) : O.IsComplete := by
  intro A Ω c eA ne eΩ big inf ew le
  have key (D) (eD : (K.sheaves reg R).Eff D) (l : D ≤ A) (u) (eu : (K.sheaves reg R).Eff u) (b : Below u Ω) :
      ∃ M : IsomorphismClass 𝔸 R, Big.of M = (E.cone (K.form (K.deg D))).cone (K.form (K.deg u)) ∧ (K.sheaves reg R).LiesOn z M := by
    obtain ⟨X, e⟩ := ((E.cone (K.form (K.deg D))).cone (K.form (K.deg u))).exists_mk
    rw [← e]
    obtain ⟨⟨g, pg, rfl⟩, ⟨a, pa, rfl⟩, ⟨o, po, rfl⟩, ⟨d, pd, rfl⟩, ⟨u, pu, rfl⟩, ⟨w, pw, hw⟩, m, hm⟩ :=
      And.intro (K.of_eff ez) (And.intro (K.of_eff eA) (And.intro (K.of_eff eΩ) (And.intro (K.of_eff eD) (And.intro (K.of_eff eu) (And.intro (K.of_eff ew) (K.mem_div.1 inf))))))
    simp only [deg_ord] at e
    have pc : 0 ≤ K.ord ((c : ℝ) • g) := by rw [map_smul]; exact smul_nonneg c.cast_nonneg pg
    obtain ⟨C, -, b⟩ := b
    obtain ⟨n, k⟩ := nil_iff.1 <| K.nil_mono (b := (c : ℝ) • g + w) ((le_inf pa po).trans hm.ge) (by rw [map_add]; exact add_nonneg pc pw) 1
      (fun p => by simp only [map_add, map_smul, hw, hm, Pi.add_apply, Pi.sup_apply, Pi.sub_apply]; grind) <| K.nil_inf pa po hm
        (K.nil_mono pd pa 1 (fun p => by simpa using l p) (has_nil _ _ _ (e.trans cone_comm))) (K.nil_mono pu po C (fun p => le_of_abs_le (b p)) (has_nil _ _ _ e))
    have inv := (((avoids w (funext fun p => by have := le p; have := pg p; simp only [hw, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *; grind)).cone
      (avoidsClass _) (fun _ g h => h.twist g) _).cone (avoidsClass _) (fun _ g h => h.twist g) _ _ e).pow n
    rw [K.form_add pc pw, mul_pow, K.form_smul pg, ← pow_mul] at k
    replace k : Kills (K.form g ^ (c * n)) (𝟙 X) := by
      obtain ⟨i, h⟩ := exists_times_mul (K.form g ^ (c * n)) (K.form w ^ n) X
      have : IsIso (X.times (K.form w ^ n).cen (K.form w ^ n).g) := inv
      rw [kills_id.1 k] at h
      exact kills_id.2 (zero_of_comp_mono _ (zero_of_comp_mono i.hom (by first | exact h.symm | exact (Category.assoc ..).trans h.symm)))
    generalize c * n = n at k
    have eff : (K.sheaves reg R).Eff ((n : ℝ) • K.ord g) := ⟨Submodule.smul_mem _ _ ez.1, smul_nonneg n.cast_nonneg pg⟩
    have := cones eff ⟨n, n.cast_nonneg, fun p => (abs_of_nonneg (eff.2 p)).le⟩
    rw [map_smul, deg_ord, K.form_smul pg] at this
    obtain ⟨M, h⟩ := exists_of_kills k (M := (IsomorphismClass.cone (K.form d) (O.cone ((n : ℝ) • K.ord g))).cone (K.form u))
      (by rw [of_cone, of_cone, this, e, cone_comm (y := K.form d), cone_comm (y := K.form u)])
    exact ⟨M, h, isoClass_out M ▸ (K.liesOn_ord pg).2 (nil_iff.2 ⟨n, kills_iso (mk_eq.1 h).some.symm k⟩)⟩
  obtain ⟨F, f⟩ := K.exists_formal reg fun u a b => (key A eA le_rfl u a b).imp fun _ => And.left
  refine ⟨F, fun u a b => K.liesOn_of_cone reg eA ((f a b).trans cone_comm), fun u a b => ?_, of_injective ?_, fun ι _ D e sum => ?_⟩
  · obtain ⟨M, h, on⟩ := key A eA le_rfl u a b
    rwa [of_injective ((f a b).trans h.symm)]
  · rw [f ez big, cone_comm, ← cones ez ⟨1, zero_le_one, fun p => (abs_of_nonneg (ez.2 p)).trans_le (one_mul _).ge⟩]
    exact of_cone.symm
  obtain ⟨F', f', s⟩ := K.exists_splits reg e (Finset.nonempty_of_sum_ne_zero (sum.trans_ne ne))
    (fun i => key _ (e i) (sum ▸ Finset.single_le_sum (fun i _ => (e i).2) (Finset.mem_univ i))) fun i b => ⟨_, cones (e i) b⟩
  exact s.congr fun u a b => of_injective (by rw [f a b, f' a b, sum])

end Cox
end FormsAsCovers.Tests
