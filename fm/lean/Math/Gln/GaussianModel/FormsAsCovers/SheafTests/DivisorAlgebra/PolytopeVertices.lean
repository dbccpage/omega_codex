import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.NoetherNormalisationKoszul
import Gln.GaussianModel.AllRanks.Variety.FreePolytopes
import Gln.GaussianModel.AllRanks.Families.Koszul
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes

noncomputable section
namespace FormsAsCovers.Tests.Sec
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology
open scoped ENNReal
open Finset RamanujanBound
variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d) {L Q U V : Val E → ℝ}

theorem le_of_Rk {A B : Submodule (Values K)ᵐᵒᵖ X.Amb} (g : B.FG) (h : Rk A B = 0) : A ≤ B := by
  have := X.saturated_bot.sup_of_field g
  simp only [bot_sup_eq, sup_bot_eq] at this
  exact this h

theorem exactFrom : ExactFrom X.Γ 0 := .of_segments .zero (fun _ _ l => X.Γ_mono l) fun _ p => X.Γ_exact (by simpa using p)

theorem fwdDiff_vol (q : IsPolytope Q) (l : IsPolytope L) : (fwdDiff 1)^[d + 1] (fun a : ℕ => X.vol (Q + a • L)) = 0 := funext fun a => by
  have := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := (.C (Chow.of L) * .X + .C (Chow.of Q)) ^ d) (n := d + 1)
    ((Polynomial.natDegree_pow_le_of_le d Polynomial.natDegree_linear_le).trans_lt (by simp))) a
  have e (a : ℕ) : Chow.of (Q + a • L) = Chow.of L * a + Chow.of Q := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul, ← add_assoc, Chow.of_add (q.add (l.nsmul a)).toric l.toric, ih]; push_cast; ring
  replace this := congrArg (X.numbers.num · / d.factorial) this
  simp only [fwdDiff_iter_eq_sum_shift, map_sum, map_zsmul, sum_div, X.vol_eq (q.add (l.nsmul _)), e] at this ⊢
  simpa [mul_div_assoc] using this

abbrev Cen := Subring.center X.Lim

def cenUnit : AddChar E (Cen X) := ⟨fun φ => ⟨X.unit φ, Subring.mem_center_iff.2 fun a => (X.commute_unit φ a).symm⟩,
  Subtype.ext X.unit.map_zero_eq_one, fun _ _ => Subtype.ext (X.unit.map_add_eq_mul ..)⟩

def scalars : Subring (Cen X) where
  __ := (X.𝒜 0).comap (Cen X).subtype.toAddMonoidHom
  one_mem' _ _ m := by simpa using m
  mul_mem' h k := by simpa using X.mul_mem h k

theorem exists_scalars [Algebra ℚ K] : ∃ t : ℝ → scalars X, Pairwise fun x y => IsUnit (t x - t y) := by
  let f : (ℕ → ℚ) →+* X.Lim := (UltraPower.mk late : (ℕ → X.F) →+* X.Lim).comp ((algebraMap ℚ X.F).compLeft ℕ)
  have c q : f q ∈ Cen X := Subring.mem_center_iff.2 fun s => by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    exact (map_mul ..).symm.trans (.trans (congrArg _ (funext fun n => (Algebra.commutes (q n) (s n)).symm)) (map_mul ..))
  let g : (ℕ → ℚ) →+* scalars X := (f.codRestrict _ c).codRestrict _ fun q => by
    have := X.const_mem (.mk late fun n => algebraMap ℚ K (q n))
    rwa [emb_mk] at this
  choose q _ _ t using fun x : ℝ => x.exists_seq_rat_strictMono_tendsto
  refine ⟨fun x => g (q x), fun x y n => .of_mul_eq_one (g (q x - q y)⁻¹) ?_⟩
  rw [← map_sub, ← map_mul, ← map_one g]
  refine Subtype.ext (Subtype.ext ((UltraPower.mk_eq_mk late).2 (tendsto_const_nhds.congr' ?_)))
  filter_upwards [Nat.hyperfilter_le_atTop (((t x).sub (t y)).eventually_ne (sub_ne_zero.2 n))] with i (h : _ ≠ _)
  simp [mul_inv_cancel₀ (show q x i - q y i ≠ 0 from mod_cast h), -map_mul]

structure IsParams (L : Val E → ℝ) (x : Fin (d + 1) → Cen X) : Prop where
  mem (i) : (x i).1 ∈ X.𝒜 L
  exact {Q : Val E → ℝ} : IsPolytope Q → ExactMod x (fun a => X.Γ (Q + a • L)) ⊥ 0

theorem exists_params [Algebra ℚ K] (l : IsPolytope L) {s : Finset E} (le : ∀ φ ∈ s, ∀ G : Val E, G φ ≤ L G) (ge : ∀ G : Val E, ∃ φ ∈ s, L G ≤ G φ) :
    ∃ x, IsParams X L x ∧ ∀ i, x i ∈ Submodule.span (scalars X) (cenUnit X '' s) := by
  have : Countable E := have := X.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {Q : Val E → ℝ // IsPolytope Q} := Function.Surjective.countable
    (f := fun s : {s : Finset E // s.Nonempty} => ⟨_, s.1, s.2, rfl⟩) fun ⟨_, s, h, e⟩ => ⟨⟨s, h⟩, Subtype.ext e.symm⟩
  let : LinearOrder s := .lift' _ s.equivFin.injective
  have mem {f} (m : f ∈ Submodule.span (scalars X) (cenUnit X '' s)) : f.1 ∈ X.𝒜 L := Submodule.span_induction (p := fun f _ => f.1 ∈ X.𝒜 L)
    (by rintro _ ⟨φ, m, rfl⟩; exact X.unit_mem (le φ m)) (X.𝒜 L).zero_mem (fun _ _ _ _ => (X.𝒜 L).add_mem) (fun c _ _ h => zero_add L ▸ X.mul_mem c.2 h) m
  obtain ⟨t, many⟩ := exists_scalars X
  refine (exists_parameters (u := fun φ : s => cenUnit X φ) (V := .span _ (cenUnit X '' s)) (N := fun (Q : {Q // IsPolytope Q}) a => X.Γ (Q.1 + a • L)) many Rk
    (fun _ _ => le_of_Rk X) (fun _ _ => X.fg_Γ _) (fun _ _ => Rk_ne_top (X.fg_Γ _) _) (fun Q f m a v h => X.Γ_mono (le_of_eq (by module)) (mem m _ v h))
    (fun φ => Submodule.subset_span ⟨_, φ.2, rfl⟩) (fun Q a _ c m z => ?_) fun Q => fwdDiff_vol X Q.2 l).imp
    fun x h => ⟨⟨fun i => mem (h.1 i), fun q => h.2 ⟨_, q⟩⟩, h.1⟩
  have e (T : Finset s) : 0 + (Q.1 + a • L) + ∑ _ ∈ T, L = Q.1 + (a + #T) • L := by rw [sum_const]; module
  obtain ⟨b, k, rfl⟩ := (exactFrom X).koszul (cenUnit X) (fun φ P _ v m => X.map_Γ φ P ▸ Submodule.mem_map_of_mem m) (φ := fun φ : s => φ.1) (fun _ => l)
    (fun φ => le φ φ.2) (by simpa using ge) (Q.2.add (l.nsmul a)) (c := c) (fun T => e T ▸ m T) (funext z)
  exact ⟨b, fun T => X.Γ_mono (e T).le (k T), by simp⟩

variable {X} {x : Fin (d + 1) → Cen X}

theorem IsParams.onto (h : IsParams X L x) (q : IsPolytope Q) {v} (m : v ∈ X.Γ (Q + (d + 1) • L)) :
    ∃ w : Fin (d + 1) → X.Amb, (∀ i, w i ∈ X.Γ (Q + d • L)) ∧ ∑ i, (x i).1 • w i = v := by
  obtain ⟨b, m, e⟩ := h.exact q 0 le_rfl (fun T => if T = univ then v else 0) (fun T => by split <;> simp only [*, card_fin, zero_add, zero_mem])
    fun T => sum_mem fun i _ => by simp [show T.erase i ≠ univ from fun e => notMem_erase i T (e ▸ mem_univ i)]
  refine ⟨fun i => Koszul.sign i univ • b (univ.erase i), fun i => zsmul_mem (by simpa using m (univ.erase i)) _, ?_⟩
  have := sub_eq_zero.1 (e univ)
  simp only [ite_true] at this
  exact (sum_congr rfl fun _ _ => smul_comm ..).trans this.symm

theorem IsParams.exists_one (h : IsParams X L x) (l : IsPolytope L) : ∃ b : Fin (d + 1) → X.Lim, ∑ i, x i * b i = 1 := by
  obtain ⟨φ, m : ∀ G : Val E, G φ ≤ L G⟩ := IsPolytope.nonempty l
  obtain ⟨b, -, e⟩ := X.exists_solution (g := fun (_ : Unit) i => x i) (a := fun _ => X.unit ((d + 1) • φ)) (D := fun _ => d • L) <| .of_forall fun n ξ k =>
    (h.onto (X.isPolytope_narrow n) (add_comm ((d + 1) • L) _ ▸ X.unit_mem (fun G => (map_nsmul ..).trans_le (nsmul_le_nsmul_right (m G) _)) _ ξ k)).imp
      fun _ h => ⟨add_comm (d • L) _ ▸ h.1, fun _ => h.2⟩
  exact ⟨fun i => b i * X.unit (-((d + 1) • φ)), by simp only [← mul_assoc, ← sum_mul, e (), ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]⟩

variable (X) in
theorem exists_params_sup [Algebra ℚ K] (u : IsPolytope U) (v : IsPolytope V) : ∃ x, IsParams X (U ⊔ V) x ∧ ∀ i, (x i).1 ∈ X.𝒜 U ⊔ X.𝒜 V := by
  classical
  have l := u.sup v
  obtain ⟨⟨s, hs, rfl⟩, t, ht, rfl⟩ := And.intro u v
  refine (exists_params X l (s := s ∪ t) (fun φ m G => (le_sup' G m).trans (sup'_union hs ht G).le)
    fun G => (le_sup'_iff _).1 (sup'_union hs ht G).ge).imp fun x h => ⟨h.1, fun i => ?_⟩
  refine Submodule.span_induction (p := fun (f : Cen X) _ => f.1 ∈ X.𝒜 _ ⊔ X.𝒜 _) ((Set.forall_mem_image (f := cenUnit X)).2 fun φ m => ?_) (AddSubgroup.zero_mem _)
    (fun _ _ _ _ => AddSubgroup.add_mem _) (fun c f _ h => ?_) (h.2 i)
  · exact (mem_union.1 m).elim (fun m => AddSubgroup.mem_sup_left (X.unit_mem fun G => le_sup' G m)) fun m => AddSubgroup.mem_sup_right (X.unit_mem fun G => le_sup' G m)
  · obtain ⟨a, p, b, q, e⟩ := AddSubgroup.mem_sup.1 h
    exact AddSubgroup.mem_sup.2 ⟨_, X.𝒜_mono (zero_add _).le (X.mul_mem c.2 p), _, X.𝒜_mono (zero_add _).le (X.mul_mem c.2 q), by rw [← mul_add, e]; rfl⟩

variable (X) in
theorem skoda [Algebra ℚ K] (u : IsPolytope U) (v : IsPolytope V) (q : IsPolytope Q) :
    X.Γ (Q + (d + 1) • (U ⊔ V)) ≤ X.Γ (U + (Q + d • (U ⊔ V))) ⊔ X.Γ (V + (Q + d • (U ⊔ V))) := fun _ m => by
  obtain ⟨x, h, s⟩ := exists_params_sup X u v
  obtain ⟨w, k, rfl⟩ := h.onto q m
  refine sum_mem fun i _ => ?_
  obtain ⟨a, p, b, q, e⟩ := AddSubgroup.mem_sup.1 (s i)
  rw [← e, add_smul]; exact Submodule.add_mem_sup (p _ _ (k i)) (q _ _ (k i))

end FormsAsCovers.Tests.Sec
