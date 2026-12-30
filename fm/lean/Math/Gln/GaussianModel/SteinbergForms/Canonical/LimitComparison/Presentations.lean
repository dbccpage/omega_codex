import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.LimitSymmetry

noncomputable section
namespace SteinbergForms.Canonical.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱)

abbrev far (s : Φ) (Z : A.Side) (v : Width) (F : Filling.Divisor n) (B : ℕ → Fn.Sub Unit) (j : ℕ × ℕ) : ℝ :=
  (A.fibre j.2).Y.far A.ratio (.std n (A.widths s v)) F (fun y => (A.fibre j.2).map y (𝓕.act s (B j.1))) (Z j.2)

abbrev Presented (s : Φ) (Z : A.Side) (v : Width) (F : Filling.Divisor n) (l : Filter ℕ) (B : ℕ → Fn.Sub Unit) : Prop := Filling.Presented A.ratio (.std n (A.widths s v)) F (l.curry (𝒱 : Filter ℕ))
  (fun j => (A.fibre j.2).Y.toFibre) (Z ·.2) fun j y => (A.fibre j.2).map y (𝓕.act s (B j.1))

theorem widths_eq (s v k) : A.widths s v k = A.scale k * (𝓕.scaling s).scale (A.swap k) * v (A.swap k) := (width_eq ((𝓕.scaling s).scale * v) k).trans (mul_assoc ..).symm

variable {A} {s : Φ} {Z : A.Side} {size : ℝ} {l : Filter ℕ} {B : SteinbergForms.Frame Fn 𝔾c 𝓜.P} {ψ : Cell 𝔾c} {rel : ℕ → Fn.Sub Unit} (L : A.Limit)
  (late : Sections.Late 𝓜.v.toGround size l B ψ rel) (off : ∃ U, (∀ i, Disjoint U (A.fibre i).Y.sites) ∧ B.sites ⊆ U ∧ ∀ k, On U (rel k)) {v : Width}
  (wide : ∀ k, n ^ 3 * (6 * n * (|size| + 1)) ≤ v k)

include off in
theorem exists_sites (k) : ∃ S : Set Site, S.Countable ∧ (∀ i, Disjoint S (A.fibre i).Y.sites) ∧ On S (𝓕.act s (term 𝓜 B ψ (rel k))) := by
  obtain ⟨S, c, o⟩ := GaussianFoundations.exists_on (term 𝓜 B ψ (rel k))
  obtain ⟨U, d, l, r⟩ := off
  exact ⟨S ∩ U, c.mono (by simp), fun i => (d i).inter_left' _, SitedFieldEmbedding.on _ (On.inter o (Class.sup _ (Class.inf _ (On.mono B.on_space l) (r k)) (On.mono (B.on_K ..) l)))⟩

variable (A s) in
include wide in
theorem poles_le : letI m := (6 * n * (|size| + 1)) • A.widths s 1; 0 ≤ m ∧ n ^ 3 • m ≤ A.widths s v := forall_and.1 fun k => by
  have := mul_pos (A.scale_pos k) ((𝓕.scaling s).scale_pos (A.swap k))
  simp only [Pi.smul_apply, widths_eq, Pi.one_apply, Pi.zero_apply, mul_one, smul_eq_mul]
  exact ⟨by positivity, by rw [nsmul_eq_mul, Nat.cast_pow]; nlinarith [wide (A.swap k)]⟩

variable [IsRich E'] [IsRich Fn]

include late in
theorem Limit.splitting (c) {ε} (p : 0 < ε) : letI m := (6 * n * (|size| + 1)) • A.widths s 1
    ∀ᶠ k in l, ∃ t, ∃ θ > 0, ∀ᶠ i in L.𝒰, ∃ (u : _) (p : Option Unit → _), letI Y := (A.fibre (L.π i)).Y.toFibre
      Y.Splitting (fun _ y => (A.fibre (L.π i)).map y (𝓕.act s (term 𝓜 B ψ (rel k)))) (.corner m c) ε u p ∧ Map.Flat Y θ ε u ∧
        ∀ o, Y.gauss.Vanishes (.corner m c + ε • Filling.Divisor.std n 1) (-(t * (L.c * A.M (L.π i))) - 2) (p o) := by
  have := X.smooth; have := X.generating
  refine ((L.steady s).exists_splitting (L.coverings s).pulls (Map.Dominates.bounded (L.isMatch s (X.hasSpecialPoints ∅)).dominates) L.scaled.pos late c p).mono fun k =>
    .imp fun _ => .imp fun _ => .imp_right fun h => h.mono fun i => .imp fun _ => .imp fun _ => .imp_left fun h => ?_
  have := h.total
  simp only [(A.mapping s (L.π i)).sup_parts (late.within.1 ()) ψ (late.const k), map_mapping] at this; exact this

variable [Unbounded l]

include L late off wide in
theorem Limit.exists_presented (cut : ∀ i, (A.fibre i).Y.HasCut (Z i) A.ratio) : ∃ F, A.Presented s Z v F l fun k => term 𝓜 B ψ (rel k) := by
  have : Unbounded (l.curry (𝒱 : Filter ℕ)) := let ⟨_, h⟩ := ‹Unbounded l›; ⟨_, h.comp (tendsto_fst.mono_left curry_le_prod)⟩
  have := SteinbergForms.Filling.Split.presented (l := l.curry (𝒱 : Filter ℕ)) (Y := fun j => (A.fibre j.2).Y.toFibre) (D := .std n (A.widths s v))
    (A := fun j (_ : Option Unit) y => (A.fibre j.2).map y (𝓕.act s (term 𝓜 B ψ (rel j.1))))
    ⟨(A.poles_le s wide).1, fun j => (exists_sites (s := s) off j.1).imp fun _ h => ⟨h.1, h.2.1 _, fun _ _ => SitedFieldEmbedding.on _ h.2.2⟩, fun c _ p => eventually_curry_iff.2 <|
      (L.splitting (s := s) late c p).mono fun _ ⟨_, _, _, h⟩ => Ultrafilter.frequently_iff_eventually.1 (L.tendsto.frequently (h.mono fun _ ⟨_, _, h, _⟩ => ⟨_, _, h⟩).frequently)⟩
    (cut ·.2) ((A.poles_le s wide).2.trans (Filling.Divisor.deg_std _).ge)
  unfold Sections.total at this; simp only [Finset.sup_const Finset.univ_nonempty] at this; exact ⟨_, this⟩

include late off wide in
theorem Limit.presents {r W c F u w} (far : ∀ S : Set Site, S.Countable → L.fibre.sites ⊆ S → Nonempty (L.fibre.Far (Z <| L.π ·) A.ratio W c S))
    (pres : A.Presented s Z v F l fun k => term 𝓜 B ψ (rel k)) (one : 1 ≤ (L.chart r).scale) (source : A.widths r u = A.widths s v)
    (target : (6 * n * (|size| + 1)) • A.widths s 1 + 2 ≤ A.widths r w) : (L.chart r).Presents (L.side Z) A.ratio W c u w l 𝒱
      (fun k x => L.gauss.val x (𝓕.act s (term 𝓜 B ψ (rel k)))) (A.far s Z v F fun k => term 𝓜 B ψ (rel k)) := fun U δ pδ ε pε => by
  filter_upwards [L.fibre.presents (A := fun k i y => (A.fibre (L.π i)).map y (𝓕.act s (term 𝓜 B ψ (rel k)))) ((A.big.comp L.tendsto).const_mul_atTop L.c_pos)
    (A.poles_le s wide).1 (A.poles_le s wide).2 target (fun k => (exists_sites (s := s) off k).imp fun _ h =>
      ⟨h.1, L.fibre.sites_eq ▸ Set.disjoint_iUnion_right.2 fun _ => h.2.1 _, fun _ _ => SitedFieldEmbedding.on _ h.2.2⟩) (fun c _ => L.splitting late c) far
    (pres.comp (f := Prod.map id L.π) (fun _ m => Eventually.mono (f := l) m fun _ k => L.tendsto k)) U (show 0 < δ / 9 by positivity) pε] with k ⟨S, G, b, a, reg, ⟨cut, int⟩, near⟩
  replace reg := reg.imp_right <| And.imp_right <| And.imp_right (·.trans (show δ / 9 ≤ δ by linarith))
  refine ⟨S, ⟨G.toGauge, G.number, G.long, G.power, G.side⟩, b, a, by rwa [L.div_eq, L.div_eq, L.div_eq, map_add (A.widths r), source],
    ⟨by simpa only [val_eq] using cut, Fibre.integral_iff.1 (Sequence.Limit.widen int.vanishes ?_ (by simp [L.fibre.height_eq])).integral, cut.off⟩,
    Ultrafilter.frequently_iff_eventually.1 (L.tendsto.frequently (by simpa only [L.fibre.unit_eq, one_mul] using near.frequently))⟩
  rw [← map_smul]; exact Sequence.Limit.std_le fun k => show δ / 9 * 1 ≤ _ * δ by grw [← one k]; simp; linarith

end SteinbergForms.Canonical.Approach
