import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.LatticeIntersectionEstimates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.ShortLatticeRelations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Topology Far.Halves.Kept
open FormsAsCovers.Summit.Robustness.Bridge
open Grand.Variety (late emb ev od)
open Diagonal (exists_dvd_both gauge_share range_le_of_dvd)
open FormsAsCovers.Blur.ModuleRanks (Setup)
open FormsAsCovers.Summit.Robustness.Bridge.Terms (seq good)
open scoped ENNReal NNReal

theorem exists_exchange (K : Type) {F : Type} [OpField K] [OpField F] [Variety.Consts K F] [Variety.Serves K F] (l : List F) :
    ∃ θ : Kˣ, ∀ x ∈ l, emb K F θ * ev x = od x * emb K F θ := by
  obtain ⟨g, e⟩ : ∃ g : Laurent.Sym, ∀ x : F, g • ev x = od x := ⟨TestsBoundedBy.halves.permCongr (.sumComm ..), fun x =>
    Variety.smul_move (by simp [TestsBoundedBy.even, TestsBoundedBy.odd]) x⟩
  obtain ⟨_, ⟨θ, rfl⟩, -, h⟩ := Variety.Serves.out (K := K) (F := F) g ∅ (fun i => ev (l.getD i 0)) Set.countable_empty nofun
  exact ⟨θ, List.forall_mem_iff_getElem.2 fun i m => by simpa only [List.getD_eq_getElem _ _ m, e] using! h i⟩

section
variable {K F R V : Type} [OpField K] [OpField F] [Variety.Consts K F] [Variety.Serves K F] [Ring R] [AddCommGroup V] [Module R V] (G : QuaternionForms.Gauge R) {ψ : F × F →+* Module.End R V}
  {U W : Submodule R V} (u : ∀ c, U ≤ U.comap (ψ (emb K F c, emb K F c)))
include u

theorem gauge_shares (fin : G U ⊥ ≠ ∞) (a b : F × F) : G (U ⊓ ((ψ a).range ⊔ (ψ b).range)) ⊥ ≤ .ofReal (‖a.1‖ + ‖a.2‖ + (‖b.1‖ + ‖b.2‖)) * G U ⊥ := by
  obtain ⟨⟨x, x₁, x₂, x₃⟩, y, y₁, y₂, y₃⟩ := And.intro (exists_dvd_both a.1 a.2) (exists_dvd_both b.1 b.2)
  obtain ⟨z, z₁, z₂, z₃⟩ := exists_dvd_both x y
  refine (G.mono_left (inf_le_inf_left _ (sup_le (range_le_of_dvd ψ (a := (z, z)) (prod_dvd_iff.2 ⟨z₁.trans x₁, z₁.trans x₂⟩))
    (range_le_of_dvd ψ (prod_dvd_iff.2 ⟨z₂.trans y₁, z₂.trans y₂⟩))))).trans ((gauge_share K G (ψ.comp ((RingHom.id F).prod (.id F))) u fin z).trans ?_)
  rw [← ofReal_norm]; gcongr; linarith

theorem gauge_odd (w : ∀ c, W ≤ W.comap (ψ (emb K F c, emb K F c))) (a b : F × F) :
    G (U.map (ψ (od a.1, od a.2))) (W ⊔ (ψ (od b.1, od b.2)).range) ≤ G (U.map (ψ (ev a.1, ev a.2))) (W ⊔ (ψ (ev b.1, ev b.2)).range) := by
  obtain ⟨θ, e⟩ := exists_exchange K [a.1, a.2, b.1, b.2]
  simp only [List.forall_mem_cons] at e
  have comm {x y : F} (p : emb K F θ * ev x = od x * emb K F θ) (q : emb K F θ * ev y = od y * emb K F θ) (v) :
      ψ (emb K F θ, emb K F θ) (ψ (ev x, ev y) v) = ψ (od x, od y) (ψ (emb K F θ, emb K F θ) v) := by simp only [← Module.End.mul_apply, ← map_mul ψ, Prod.mk_mul_mk, p, q]
  refine (G.mono ?_ ?_).trans (G.map_le (ψ (emb K F θ, emb K F θ)) ..)
  · rintro _ ⟨v, m, rfl⟩
    exact ⟨_, ⟨_, u ↑θ⁻¹ m, rfl⟩, (comm e.1 e.2.1 _).trans (congrArg _ (by rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, ← map_mul]; simp [Prod.mk_one_one]))⟩
  rw [Submodule.map_sup]
  exact sup_le_sup (Submodule.map_le_iff_le_comap.2 (w _)) (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (comm e.2.2.1 e.2.2.2.1 v).symm⟩)
end

theorem eventually_terms {P K : Type} [Divisors P] [OpField K] {d e} {X : Summit.Model P d} {Y : Blur.True.Polarised K Unit e} (f : Y.F →ₒ X.self.Fn) (x : Y.F)
    (s r : Robustness.Bridge.Terms f) {ε}
    (l : ‖UltraPower.diag late x * Robustness.Bridge.Terms.lim f s - Robustness.Bridge.Terms.lim f r‖ < ε) : ∀ᶠ i in late, ‖f x * seq f s i - seq f r i‖ ≤ ε :=
  (UltraPower.tendsto_rank late ((fun _ => f x) * seq f s - seq f r)).eventually_le_const <| ((congrArg _ (by
    simp only [map_sub, map_mul, Robustness.Bridge.Terms.mk_seq, UltraPower.map_diag]; rfl)).trans ((UltraPower.map late f).rank_map _)).trans_lt l

theorem norm_proportionalRows {F F' : Type} [OpField F] [OpField F'] (f : F →ₒ F') (o s r : F') (a b : F) : ‖o * f a * s - r‖ ≤ ‖a - b‖ + ‖o * f b * s - r‖ := by
  grw [norm_sub_le_norm_sub_add_norm_sub _ (o * f b * s), ← sub_mul, ← mul_sub, ← map_sub, OpField.rank_mul_le_left, OpField.rank_mul_le_right, f.rank_map]

theorem norm_moved {F : Type} [OpField F] (γ : F →ₒ F) (x : F) {s r s' r' : UltraPower F late} (a : s' = .map late γ s) (b : r' = .map late γ r) :
    ‖UltraPower.diag late (γ x) * s' - r'‖ = ‖UltraPower.diag late x * s - r‖ := by
  rw [a, b, ← UltraPower.map_diag, ← map_mul, ← map_sub, (UltraPower.map late γ).rank_map]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {c : Setup L n}
  [Variety.Consts (Op (Blur.True.ground c.𝓖).k.lin) X.self.Fn] {far} (Z : Widths X far) (Q : ℕ → P → ℝ) (f : c.M.X.F →ₒ X.self.Fn) (g : c.𝔾) (e₀ D : ℚ)
local notation "𝐥" => Bridge.Terms.lim f

structure Frac where
  e : ℚ
  a : Op (Sht (matrices L) n)
  (s s' r r' : Bridge.Terms f)
  mem : e ∈ Set.Ioc 0 e₀
  den : s ∈ (good Z Q f).sec e ∧ s' ∈ (good Z Q f).sec e
  num : r ∈ (good Z Q f).sec (D + e) ∧ r' ∈ (good Z Q f).sec (D + e)
  near : ‖Robustness.origin c D * Far.Halves.Kept.fam c a * 𝐥 s - 𝐥 r‖ ≤ e
  unit : IsUnit (𝐥 s)
  comm : Commute (𝐥 s) (Far.Halves.Kept.fam c a)
  moved : 𝐥 s' = .map late (c.M.acts.hom g) (𝐥 s) ∧ 𝐥 r' = .map late (c.M.acts.hom g) (𝐥 r)

abbrev letters (a : Op (Sht (matrices L) n)) := (f (c.M.acts.hom g (letter D a)), f (letter D a))

variable {Z Q f g e₀ D}

abbrev Frac.error (F : Frac Z Q f g e₀ D) (a) (i : ℕ) := letters f g D a * (seq f F.s' i, seq f F.s i) - (seq f F.r' i, seq f F.r i)

theorem Frac.eventually_error (F : Frac Z Q f g e₀ D) {a} (le : ‖a - F.a‖ ≤ 2 * e₀) : ∀ᶠ i in late, ‖(F.error a i).1‖ + ‖(F.error a i).2‖ ≤ 8 * e₀ := by
  have z : (0 : ℝ) < F.e ∧ (F.e : ℝ) ≤ e₀ := mod_cast F.mem
  have small : ‖UltraPower.diag late (letter (c := c) D a) * 𝐥 F.s - 𝐥 F.r‖ < 4 * e₀ :=
    ((congrArg (‖· * 𝐥 F.s - 𝐥 F.r‖) (map_mul (UltraPower.diag late) ..)).trans_le ((norm_proportionalRows (Far.Halves.Kept.fam c) (Robustness.origin c D) (𝐥 F.s) (𝐥 F.r) a F.a).trans
      (add_le_add le F.near))).trans_lt (by linarith only [z.1, z.2])
  exact ((eventually_terms f _ _ _ ((norm_moved _ _ F.moved.1 F.moved.2).trans_lt small)).and (eventually_terms f _ _ _ small)).mono fun _ h =>
    (add_le_add h.1 h.2).trans_eq (by ring)

variable (Z Q f g e₀) in
theorem exists_witnesses (𝓐 : Finset (Op (Sht (matrices L) n))) : ∃ 𝓢 : Set (ℚ × c.R), 𝓢.Countable ∧ ∀ ⦃D⦄ (F : Frac Z Q f g e₀ D), ∀ x ∈ 𝓐, ‖F.a - x‖ ≤ e₀ →
    ∃ W : Frac Z Q f g e₀ D, ‖W.a - x‖ ≤ e₀ ∧ (W.e, 𝐥 W.s) ∈ 𝓢 ∧ (D + W.e, 𝐥 W.r) ∈ 𝓢 :=
  ⟨⋃ (D) (x : 𝓐) (h : ∃ F : Frac Z Q f g e₀ D, ‖F.a - x‖ ≤ e₀), {(h.choose.e, 𝐥 h.choose.s), (D + h.choose.e, 𝐥 h.choose.r)},
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (Set.toFinite _).countable, fun D F x m l =>
    have h : ∃ F : Frac Z Q f g e₀ D, ‖F.a - x‖ ≤ e₀ := ⟨F, l⟩
    ⟨h.choose, h.choose_spec, Set.mem_iUnion₂.2 ⟨D, ⟨x, m⟩, Set.mem_iUnion.2 ⟨h, .inl rfl⟩⟩, Set.mem_iUnion₂.2 ⟨D, ⟨x, m⟩, Set.mem_iUnion.2 ⟨h, .inr rfl⟩⟩⟩⟩

variable {R V : I → Type} [∀ q, Ring (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] (T : Bridge.Limit R) {ψ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (R q) (V q)}
  {term : I → ℕ} {Λ : ℚ → ∀ q, Submodule (R q) (V q)} {U U' S S' : ∀ q, Submodule (R q) (V q)} {δ : ℝ≥0∞} {B : ℝ≥0}

theorem Frac.len_le (F W : Frac Z Q f g e₀ D) (near : ‖F.a - W.a‖ ≤ 2 * e₀) (runs : Filter.Tendsto term T.𝒰 late)
    (onto : ∀ F : Frac Z Q f g e₀ D, T.len U (fun q => (Λ F.e q).map (ψ q (seq f F.s' (term q), seq f F.s (term q)))) ≤ δ)
    (keeps : ∀ F : Frac Z Q f g e₀ D, T.len (fun q => (Λ F.e q).map (ψ q (seq f F.r' (term q), seq f F.r (term q)))) U' = 0)
    (known : T.len (fun q => (Λ W.e q ⊓ (S q).comap (ψ q (seq f W.s' (term q), seq f W.s (term q)))).map (ψ q (seq f W.r' (term q), seq f W.r (term q)))) S' ≤ δ)
    (full : ∀ q k, U' q ≤ (U' q).comap (ψ q (emb X.self.C _ k, emb X.self.C _ k))) (bounded : ∀ᶠ q in T.𝒰, T.ℓ q (U' q) ⊥ ≤ B) (cheap : .ofReal (16 * e₀) * (B : ℝ≥0∞) ≤ δ) :
    T.len (fun q => (U q ⊓ S q).map (ψ q (letters f g D F.a))) (fun q => U' q ⊓ S' q ⊔ (ψ q (F.error F.a (term q))).range) ≤ 4 * δ := by
  refine le_trans ?_ ((add_le_add (add_le_add (onto F) (keeps F).le) (add_le_add (add_le_add (onto W) (add_le_add (keeps W).le known))
    (ultralimit_const₂ (𝒰 := T.𝒰) (a := δ)).le)).trans_eq (by ring))
  simp only [Limit.len, ← ultralimit_add₂]
  refine ultralimit_mono ?_
  filter_upwards [bounded, runs.eventually (W.eventually_error near), runs.eventually (F.eventually_error (a := F.a) (by simpa using F.mem.1.le.trans F.mem.2))] with q bounded x y
  have step (W : Frac Z Q f g e₀ D) (A) := defect_le_of_fraction (T.ℓ q) (W := A ⊔ (ψ q (W.error F.a (term q))).range)
    ((congrArg LinearMap.range (((ψ q).map_sub ..).trans (congrArg (· - _) ((ψ q).map_mul ..)) : ψ q (W.error F.a (term q)) = _)).ge.trans le_sup_right) (U q) (Λ W.e q) (S q)
  refine ((T.ℓ q).anti_right (sup_le_sup_right inf_le_left _)).trans ((gauge_trade _ _ (U' q ⊓ S' q) (U' q) (U' q) (ψ q (W.error F.a (term q))).range _).trans
    (add_le_add ((step F _).trans (add_le_add le_rfl ((T.ℓ q).mono (Submodule.map_mono inf_le_left) le_sup_left)))
      (add_le_add ((step W _).trans (add_le_add le_rfl (((T.ℓ q).anti_right le_sup_left).trans (((T.ℓ q).inf_le_add ..).trans
        (add_le_add ((T.ℓ q).mono_left (Submodule.map_mono inf_le_left)) le_rfl))))) (le_trans ?_ cheap))))
  rw [(T.ℓ q).eq_zero inf_le_left, (T.ℓ q).self, zero_add, zero_add]
  exact (gauge_shares _ (full q) (ne_top_of_le_ne_top ENNReal.coe_ne_top bounded) ..).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) bounded)

end FormsAsCovers.Summit.Robustness.Join
