import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SheetRelation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SideRank

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Submodule Join
open Grand.Variety (ev od emb)
open Set (Icc)
open FormsAsCovers.Blur.ModuleRanks
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N ν r : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

namespace Join
variable {R V W : Type} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {y : X.self.Fn →+* Module.End R V} {F K : Deg H → Submodule R V} {a b : Deg H}
  {u : X.self.Fnˣ}

theorem Short.Stable.map_eq (h : Short.Stable y F) (m : u.1 ∈ X.self.secs ↑(b - a) ∧ u⁻¹.1 ∈ X.self.secs ↑(a - b)) : (F b).map (y ↑u⁻¹) = F a :=
  (map_le_iff_le_comap.2 (h m.2)).antisymm ((map_unit _ u).ge.trans (map_mono (map_le_iff_le_comap.2 (h m.1))))

theorem Short.Stable.copies (h : Short.Stable y F) (ν) : Short.Stable (onColumns (Fin ν) y) fun a => .pi .univ fun _ => F a := fun _ _ _ m _ k i j => h m (k i j)

theorem Short.Stable.sides_quotient_comparison [RamanujanBound.BigLength R] (h : Short.Stable y F) (k : Short.Stable y K) (m : u.1 ∈ X.self.secs ↑(b - a) ∧ u⁻¹.1 ∈ X.self.secs ↑(a - b))
    (z : X.self.Fn →+* Module.End R W) (v : X.self.Fnˣ) {A B G C S η} (eq : F b = A ∧ K b = B)
    (ties : letI π (A : Submodule R V) := pi .univ fun _ : Fin ν => A
      Compare.IsNearIsoToQuotients ((π A).prod (map (z v) G)) S (fun k => (cond k (π A ⊓ π B) (π A)).prod (cond k (map (z v) G) (map (z v) C))) η) :
    letI π (A : Submodule R V) := pi .univ fun _ : Fin ν => A
    Compare.IsNearIsoToQuotients ((π (F a)).prod G) (S.map ((onColumns _ y ↑u⁻¹).prodMap (z ↑v⁻¹))) (fun k => (cond k (π (F a) ⊓ π (K a)) (π (F a))).prod (cond k G C)) η := by
  obtain ⟨rfl, rfl⟩ := eq
  convert ties.map (f := (onColumns _ y ↑u⁻¹).prodMap (z ↑v⁻¹)) ((injective_unit (onColumns _ y) u⁻¹).prodMap (injective_unit z v⁻¹)) using 2 with o
  on_goal 2 => cases o
  all_goals simp only [cond, LinearMap.prodMap_map_prod, Submodule.map_inf _ (injective_unit _ _), (h.copies ν).map_eq m, (k.copies ν).map_eq m, map_unit]
end Join

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Middle.Legs c) X.self.Fn] {far : Bool}

structure Join.IsJoined {I β : Type} {R V : I → Type} [∀ q, Ring (R q)] [∀ q, RamanujanBound.BigLength (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)] (Z : Bridge.Widths X far)
    (Q : ℕ → P → ℝ) (f : c.M.X.F →ₒ X.self.Fn) (l : Filter I) (term : I → ℕ) (S : I → Diagonal.Pairing X) (ray : I → Deg H) (𝓑 : Set β) (level : β → ℚ) (g : c.𝔾)
    (𝓐 : Finset (Op (Sht (matrices Ω) n))) (𝓠 : Finset ℚ) (e₀ : ℚ) (Λ B δ : ℝ≥0) (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (R q) (V q))
    (W : ℚ → β → ∀ q, Submodule (R q) (V q)) : Prop where
  base (t : ℚ) : ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, level a ≤ level b → ∀ q, ∀ s ∈ X.self.secs ((level b - level a : ℝ) • (ray q).1), (S q).x (od (ev s)) = (S q).y (od (ev s)) →
    W t a q ≤ (W t b q).comap (φ q (s, s))
  full (t b q k) : W t b q ≤ (W t b q).comap (φ q (emb X.self.C _ k, emb X.self.C _ k))
  near : ∀ t ∈ 𝓠, ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, level a ≤ level b → Λ * (level b - level a : ℝ) ≤ e₀ → ∀ᶠ q in l, ParametrisedFamilies.gauge _ (W t a q) ⊥ ≤ B ∧ ParametrisedFamilies.gauge _ (W t b q) (W t a q) ≤ δ
  ratios : ∀ b, ∀ t ∈ 𝓠, ∀ t' ∈ 𝓠, ∀ F : Frac Z Q f g e₀ (t' - t), ∀ y ∈ 𝓐, ‖F.a - y‖ ≤ e₀ →
    ∀ᶠ q in l, ParametrisedFamilies.gauge _ ((W t b q).map (φ q (letters f g (t' - t) F.a))) (W t' b q ⊔ (φ q (F.error F.a (term q))).range) ≤ δ

namespace Middle.Input
variable {E : Scene c X N far} {T a w τ e e₀ : ℚ} {m K B δ Λ η ε : ℝ≥0} (D : Input E T m) (O : E.Over X₁ H) (𝓑 : Set E.β) (level : E.β → ℚ)

def HasSteps : Prop := ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, level a ≤ level b → ∀ q, ∀ s ∈ X.self.secs ((level b - level a : ℝ) • (O.ray q).1), ∀ t, D.row t a q ≤ (D.row t b q).comap (D.acts q s)

abbrev trueSide (p : X₁.self.Fn →+* X.self.Fn) (G C : ∀ q, Join.Lattice H ((D.acts q).comp p)) (q : E.I × ℕ) : Side X₁ H (E.R q) := ⟨_, G q, C q⟩

variable {D O 𝓑 level} {S : D.Sheet} {M : Formal (Robustness.Bridge.Terms E.f) S.k} {θ : ℝ}

set_option maxHeartbeats 800000 in
theorem Sheet.Alike.exists_joined {j g ξ 𝓐} {x : Row (Robustness.Bridge.Terms E.f) S.k M.Ω} {𝓠 : Finset ℚ}
    (alike : S.Alike M ν j g a w τ δ K ξ 𝓐) (h : S.IsShort M ν a w τ δ K x) (k : Sheet.IsStep c w τ e₀ m K B δ) (a0 : 0 ≤ a)
    (built : S.IsBuilt) (le : e₀ ≤ ξ) (sub : ∀ t ∈ 𝓠, 0 ≤ t ∧ t - e + a ∈ Icc (w + w + a) τ) (grid : D.IsGrid O 𝓑 level r θ Λ) (steps : D.HasSteps O 𝓑 level) (pos : ∀ q, 0 ≤ (O.ray q).1)
    (small : 8 * δ < ε ∧ δ < η) (p : X₁.self.Fn →+* X.self.Fn) (G C : ∀ q, Join.Lattice H ((D.acts q).comp p)) (sub' : C ≤ G)
    (u v : ℚ → X.self.Fnˣ) (deg : ℚ → E.I × ℕ → Deg H)
    (orders : ∀ (t : ℚ) q, (u t).1 ∈ X.self.secs ↑((t : ℝ) • O.h q - deg t q) ∧ (u t)⁻¹.1 ∈ X.self.secs ↑(deg t q - (t : ℝ) • O.h q))
    (shows : ∀ b ∈ 𝓑, level b ∈ 𝓠 → letI row (G : ∀ q, Join.Lattice H ((D.acts q).comp p)) q := ((G q).row (deg (level b) q)).map (D.acts q (v (level b)))
      D.Shows j a (level b - e) b (η / 2) (row G) (row C)) :
    letI A := S.side O 𝓑 ⟨e - a, M.gen, M.rel⟩ x ν; letI A' := D.trueSide p G C
    ∃ (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (E.R q) ((A q).V × (A' q).V)) (W : _),
      IsJoined E.Z E.Q E.f E.T.𝒰 (E.clock.term ·.1) (E.S ·.1) O.ray 𝓑 level g 𝓐 𝓠 e₀ Λ B ε φ W ∧ (∀ q s, (A q).both (A' q) s = φ q (O.hom s, p s)) ∧
      ∀ b ∈ 𝓑, letI t := level b; t ∈ 𝓠 → ∀ᶠ q in E.T.𝒰,
        Compare.IsNearIsoToQuotients (((A q).top (A' q)).row (deg t q)) ((W t b q).map (φ q (↑(u t)⁻¹, ↑(v t)⁻¹))) ((A q).ker (A' q) · |>.row (deg t q)) (12 * η) := by
  have rel := alike.exists_relation h k a0 built le (𝓣 := 𝓠.image (· - e + a)) (Finset.forall_mem_image.2 fun t m => (sub t m).2)
  refine rel.elim fun W rel => ?_
  have mem {t} (m : t ∈ 𝓠) := Finset.mem_image_of_mem (· - e + a) m
  have val {b b' q s} (i : b ∈ 𝓑) (j : b' ∈ 𝓑) (m : s ∈ X.self.secs ((level b' - level b : ℝ) • (O.ray q).1)) : ∃ z ∈ (E.L q).𝒜 (E.base b' q - E.base b q), (E.ρ q).val z = ev s := by
    rw [grid.base b i, grid.base b' j, ← map_sub]; exact O.val q (by rwa [sub_smul] at m)
  have base (t b i b' j l q s m same) := rel.base (t := t - e + a) same (steps b i b' j l q s m) (val i j m)
  have gauge (q) := fam_eq'.trans (E.gauge q).symm
  have lt : 4 * (δ + δ : ℝ≥0∞) < ε := lt_of_eq_of_lt (by push_cast; ring) (ENNReal.coe_lt_coe.2 small.1)
  refine ⟨S.pair M ν (od.comp ev), fun t => W (t - e + a), ⟨base, fun _ => rel.full _, fun t m b i b' j l near => ?_, fun b t m t' m' => ?_⟩, fun _ _ => rfl, fun b i m => ?_⟩
  · have one (q) : 1 ∈ X.self.secs ((level b' - level b : ℝ) • (O.ray q).1) := ⟨1, X.self.all.one (smul_nonneg (mod_cast sub_nonneg.2 l) (pos q)), map_one X.self.fn⟩
    simp only [gauge]
    exact (rel.bounded _ (mem m) b).and ((Bridge.tendsto_ultralimit₂ ..).eventually_le_const ((rel.near _ (mem m) ((grid.rank b i b' j l).trans (add_le_add le_rfl near))
      (fun q v k => Set.mem_of_eq_of_mem (DFunLike.congr_fun (map_one (S.pair M ν (od.comp ev) q)) v).symm (base t b i b' j l q 1 (one q) (by simp only [map_one]) k))
      fun q => map_one (ev (F := X.self.Fn)) ▸ val i j (one q)).trans_lt ((le_mul_of_one_le_left' (by norm_num)).trans_lt lt)))
  · have := rel.ratios b _ (mem m) _ (mem m')
    rw [show t' - e + a - (t - e + a) = t' - t by ring] at this
    simp only [gauge]
    exact fun F y i l => (Bridge.tendsto_ultralimit₂ ..).eventually_le_const ((this F y i l).trans_lt lt)
  refine (rel.ties (mem m) small.2 (shows b i m) (fun q => map_mono (sub' q _)) (fun q => S.short_le 𝓑 x 0 ∅ q _)
    ((E.T.len_lim ..).symm.trans ((Bridge.gap_eq E.gauge ..).symm.trans (built.near_short i x 0 _)))).mono fun q ties => ?_
  have row : E.ψ q (O.deg q ((level b : ℝ) • O.h q)) = (level b : ℝ) • E.ω q + E.base b q := by
    rw [O.reads q _ (mod_cast (sub _ m).1), smul_add, map_add, map_smul, O.ω_eq, grid.base b i]
  have shift : level b - (e - a) = level b - e + a - 0 := by ring
  have := (S.stable O (S.short 𝓑 x (e - a) q)).sides_quotient_comparison (S.stable O ((S.carrier q).bot (E.ω q) ⟨e - a, M.gen, M.rel⟩)) (orders (level b) q) (D.acts q) _
    ⟨(congrArg _ row).trans (congrArg (fun g => ((S.restrictedGeneratorSheaf 𝓑 x.src q).row g).map ((S.carrier q).mat x.q))
      (show _ = Summit.Robustness.degree E.ω E.base (level b - e + a) b q - ((0 + x.deg : ℚ) : ℝ) • E.ω q by simp only [Summit.Robustness.degree]; push_cast; module)),
      (congrArg _ row).trans ((S.carrier q).row_twist (E.ω q) _ M.gen M.rel (e' := M.e) (h.out.choose_spec.2.2.1 ▸ shift)).2⟩ ties
  exact fun k => k.rec ((this false).imp_right fun h j => j.rec (h false) (h true)) ((this true).imp_right fun h j => j.rec (h false) (h true))

end Middle.Input
end FormsAsCovers.Summit.Robustness
