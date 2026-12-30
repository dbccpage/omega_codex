import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.ExplicitMajorants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.IntersectionScaling

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit Grand.Place FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model Topology NumberField GaussianTensorProducts.Product.Transfer Finer
open GaussianFoundations (Lin World)
open Infinity.Phase (inPhasePairs)

namespace Square.Transfers
open Grand.Toric
open Chow (of map)
variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m a d e : ℕ} {Z Z' : Numbers E a} {Y : Numbers E' m} {f : E →+ E'} {A : Val E → ℝ}

theorem of_smul (h : Transfers Z Y d f) {c : ℝ} (p : 0 < c) (eq : Z.num = c • Z'.num) : Transfers Z' Y d f := fun _ _ φ u k l => h φ u k <| by
  simpa only [top, eq, LinearMap.smul_apply, smul_eq_mul, mul_add] using mul_lt_mul_of_pos_left l p

theorem below_of_big [Module ℚ E] (h : Transfers Z Y d f) (dim : a = e + 1) (p : IsPolytope A) (pos : 0 < top Z (of A)) (Q) :
    ∃ C, ∀ {φ M}, Below Z e Q (fun G => |G φ|) M → Below Y d (fun G => A (G.comp f)) (fun G => |G (f φ)|) (C * M) := by
  subst dim
  have eq {E : Type} [AddCommGroup E] (φ : E) : of (fun G : Val E => |G φ|)⁺ = (2 : ℝ) • of (seg φ) := by
    rw [two_smul, ← Chow.of_add (isPolytope_seg φ).toric (isPolytope_seg φ).toric, ← Chow.of_sub_unit ((isPolytope_seg φ).add (isPolytope_seg φ)).toric φ]
    exact congrArg _ (funext fun G => by simp [seg]; grind)
  refine ⟨(e + 1) * Z.num (of Q * of A ^ e) / top Z (of A), fun {φ M} b => ⟨by fun_prop, fun {H} k => ?_⟩⟩
  have size := b.le p
  simp only [eq, smul_mul_assoc, map_smul, smul_eq_mul] at size ⊢
  have z := num_nonneg' Z (isPolytope_seg φ) (pow_mem (of_mem_nef p) e)
  obtain ⟨t, -, lt, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto ((e + 1) * Z.num (of (seg φ) * of A ^ e) / top Z (of A))
  have key (i) : Y.num (of (seg (f φ)) * of H ^ d) ≤ t i * Y.num (of (fun G => A (G.comp f)) * of H ^ d) := by
    have o : (0 : ℝ) < t i := (lt i).trans_le' (by positivity)
    have := h φ .zero ((free_of p).rat (t := t i) (mod_cast o))
    rw [show 0 ⊔ lin φ = seg φ from sup_comm .., Chow.of_zero, zero_add, ← one_smul ℝ (of (seg φ)), top_add_seg] at this
    refine le_of_eq_of_le ?_ ((this ?_ (free_of k)).trans_eq (by simp [Chow.map_of _ p.toric]))
    · rw [one_smul, Chow.map_of _ (isPolytope_seg φ).toric]; rfl
    simp only [top_smul, smul_pow, mul_smul_comm, map_smul, smul_eq_mul, pow_succ]
    nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).1 (lt i)) (pow_pos o e)]
  grw [ge_of_tendsto' (lim.mul_const _) key, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (num_nonneg' Y (p.comp f) (pow_mem (of_mem_nef k) d))
  field_simp; linarith

end Square.Transfers

open Filter

theorem Finer.summable_extend {a b : ℕ → ℝ} (e : ℕ ↪ ℕ) (x : Summable a) (y : Summable b) : Summable (Function.extend e a b) :=
  (((summable_extend_zero e.injective).2 x).abs.add y.abs).of_norm_bounded fun i => by
    obtain ⟨j, rfl⟩ | n := em (∃ j, e j = i)
    exacts [by simp [e.injective.extend_apply], by simp [Function.extend_apply' _ _ _ n]]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Total.Surface L n}

namespace Total

theorem Core.transfers_self (T : Core 𝓖 𝓗 S) : Square.Transfers T.count.numbers T.count.numbers (2 * frank n - 1) (.id _) := fun U A φ u a l H k => by
  have := T.variety.algebra
  simpa using (Square.transfers_compositum T.source.𝓚 T.count.𝓢 T.count.dim Joined.two_mul_frank).comap _ φ u a l (k.map (exponent 𝓖 𝓗 S))

def HasExplicitMajorants (T : Total 𝓖 𝓗 S) : Prop := ∃ W : Weights n, W.Suits T.count.numbers (2 * frank n - 1) T.variety.Q ∧
  W.Weighs T.place {q | (q.1.det, q.2) ∈ T.base ∧ q.1 ∈ T.pairs}

structure Hom (T₀ : Total 𝓖 𝓗 S₀) (T : Total 𝓖 𝓗 S) where
  surface : S₀.Hom S
  ground : T₀.ground = T.ground
  pairs : T.pairs = T₀.pairs
  mem_base {r : _ × (ℕ → ℝ)} : r ∈ T.base → (r.1, r.2 ∘ surface.index) ∈ T₀.base
  exists_place (p : T.P) : Over.val (surface.place (T.place p)) ≠ 0 → ∃ q, T₀.place q = surface.place (T.place p) ∧ majorant q ≤ majorant p ∧ weak q ≤ weak p

theorem Core.exists_weighs (T : Core 𝓖 𝓗 S) (B : Bases n) {δ₀ : Circle} {ε} (pos : 0 < ε) (spreads : T.Spreads (inPhasePairs B.K B.K' ε δ₀)) {W : Weights n}
    (suits : W.Suits T.count.numbers (2 * frank n - 1) T.variety.Q) {G : Set _} (bounded : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G})
    {P₀ : Type} [Meets (2 * frank n - 1) P₀] {x₀ : P₀ → _} (c : Carries x₀ T.count.numbers T.variety.Q {q | q.1 ∈ inPhasePairs B.K B.K' ε δ₀})
    (full : ∀ᶠ p in almost P₀, ((x₀ p).1.det, (x₀ p).2) ∈ G) :
    ∃ X : Total 𝓖 𝓗 S, X.toCore = T ∧ X.bases = B ∧ X.base = G ∧ X.pairs = inPhasePairs B.K B.K' ε δ₀ ∧ W.Weighs X.place {q | (q.1.det, q.2) ∈ X.base ∧ q.1 ∈ X.pairs} := by
  have s := T.variety.sized S.steady
  obtain ⟨P, _, x, h, k⟩ := suits.exists_carries s (livesOn_tropical (S := {q | (q.1.det, q.2) ∈ G ∧ q.1 ∈ inPhasePairs B.K B.K' ε δ₀}) T.variety S.steady T.rank
    (c.lives (full.mono fun p m => ⟨m, c.mem p⟩)) (bounded.mono fun _ => And.left))
  have places : ArePlaces {q | (q.1.det, q.2) ∈ G ∧ q.1 ∈ inPhasePairs B.K B.K' ε δ₀} T.variety x := by
    refine ⟨h, Tests.Stage.exist h.computes s.dim h.mem_units T.variety.variety,
      ⟨⟨h.chains.unit, h.chains.bound⟩, T.rank, fun _ => h.chains.fixed _, (·.2), fun _ => (h.mem _).2⟩, T.variety.Q ∘ fun p => Over.val (x p), ?_, ?_⟩
    · obtain ⟨s, ne, e⟩ := T.variety.polytope
      rw [e]; exact .sup' ne fun φ _ => .of_unit ((h.mem_units _).2 ⟨φ, rfl⟩)
    · rw [sup_of_le_left fun _ => T.variety.nonneg _, Tests.Stage.volume_eq h.computes s.dim T.variety.polytope]; exact div_pos T.variety.big (by positivity)
  obtain ⟨_, moves⟩ := T.acts.exists_moves' places fun q m g => ⟨by simpa using m.1,
    Set.mem_of_eq_of_mem (by ext : 1; exacts [rfl, congrArg (· • q.1.det) (detGL_special g).symm]) (Infinity.Phase.mapsTo_inPhasePairs B.hi B.two B.rot B.rot' g.toGL m.2)⟩
  exact ⟨⟨T, P, x, G, B, δ₀, ε, pos, spreads, places, bounded, moves, P₀, _, x₀, c, full⟩, rfl, rfl, rfl, rfl, k.1, fun m => k.all ⟨m, m.2.1.1.1.1⟩, k.3, k.4⟩

theorem exists_reweighted (T : Total 𝓖 𝓗 S) : ∃ X : Total 𝓖 𝓗 S, X.toCore = T.toCore ∧ X.bases = T.bases ∧ X.base = T.base ∧ X.HasExplicitMajorants := by
  obtain ⟨⟨W, suits⟩, _, _, _, c, full⟩ := And.intro (exists_suits (T.variety.sized S.steady)) T.full
  obtain ⟨X, a, b, e, -, k⟩ := T.exists_weighs T.bases T.pos T.spreads suits T.bounded c full
  exact ⟨X, a, b, e, W, (congrArg (fun C : Core 𝓖 𝓗 S => W.Suits C.count.numbers (2 * frank n - 1) C.variety.Q) a).mpr suits, k⟩

theorem exists_hom {T₀ : Total 𝓖 𝓗 S₀} (reweighted : T₀.HasExplicitMajorants) (persists : T₀.Persists) (f : S₀.Hom S) (C : Core 𝓖 𝓗 S) (same : T₀.ground = C.ground) {G : Set _}
    (full : ∀ A (P : Type) [Meets (2 * frank n - 1) P] (x : P → _), Over.Realises x C.variety.numbers A → ∀ᶠ p in almost P, ((x p).1.det, (x p).2) ∈ G)
    (bounded : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × (ℕ → ℝ) | (q.1.det, q.2) ∈ G ∧ (q.1.det, q.2 ∘ f.index) ∈ T₀.base}) :
    ∃ (T : Total 𝓖 𝓗 S) (g : T₀.Hom T), g.surface = f ∧ T.toCore = C ∧ T.bases = T₀.bases ∧ T.base = {r ∈ G | (r.1, r.2 ∘ f.index) ∈ T₀.base} ∧ T.HasExplicitMajorants := by
  obtain ⟨⟨c, pos, num⟩, V, ⟨⟨K, old⟩, N, sum, new⟩, first⟩ := And.intro (f.exists_num T₀.toCore C same) reweighted
  have inl : f.wide.comp (.inl ..) = .inl .. := AddMonoidHom.ext fun _ => by simp [Surface.Hom.wide]
  have spreads : C.Spreads T₀.pairs := fun dim h lives => by
    simpa only [AddMonoidHom.comp_assoc, inl] using T₀.spreads dim ((h.comap f.wide).of_smul pos num) lives
  obtain ⟨M, up⟩ : ∃ M, ∀ {φ r}, Below T₀.count.numbers (2 * frank n - 1) T₀.variety.Q (fun G => |G φ|) r →
      Below C.count.numbers (2 * frank n - 1) C.variety.Q (fun G => |G (f.wide φ)|) (M * r) := by
    obtain ⟨a, x⟩ := ((C.transfers_self.comap f.wide).of_smul pos num).below_of_big Joined.two_mul_frank T₀.variety.polytope T₀.variety.big T₀.variety.Q
    obtain ⟨b, y⟩ := C.transfers_self.below_of_big Joined.two_mul_frank C.variety.polytope C.variety.big fun G => T₀.variety.Q (G.comp f.wide)
    exact ⟨b * a, fun h => mul_assoc b a _ ▸ y (x h)⟩
  obtain ⟨U, -, N', sum', new'⟩ := exists_suits (C.variety.sized S.steady)
  have both {p : ℕ → ℝ → ℝ → Prop} {a a' b b' : ℕ → ℝ} (x : ∀ j, p (f.index j) (a j) (b j)) (y : ∀ i, p i (a' i) (b' i)) (i) :
      p i (Function.extend f.index a a' i) (Function.extend f.index b b' i) := by
    obtain ⟨j, rfl⟩ | k := em (∃ j, f.index j = i)
    exacts [by simpa only [f.index.injective.extend_apply] using x j, by simpa only [Function.extend_apply' _ _ _ k] using y i]
  let W : Weights n := ⟨V.k, V.large, Function.extend f.index V.b U.b, both (p := fun _ x _ => 0 < x) (b := 0) (b' := 0) V.pos U.pos, Function.extend f.index V.θ U.θ,
    both (p := fun _ x _ => x ∈ Set.Ioc 0 1) (b := 0) (b' := 0) V.mem U.mem, summable_extend _ V.summable U.summable⟩
  have suits : W.Suits C.count.numbers (2 * frank n - 1) C.variety.Q := ⟨⟨M * K, fun φ => by simpa [Surface.Hom.wide, mul_assoc] using up (old φ)⟩,
    _, summable_extend f.index (sum.mul_left M) sum', both (p := fun i x => Below C.count.numbers (2 * frank n - 1) C.variety.Q fun G => |G (0, .single i x)|)
      (fun j => by simpa [Surface.Hom.wide] using up (new j)) new'⟩
  obtain ⟨P, _, x, k⟩ := exists_carries (C.variety.sized S.steady) spreads.livesOn
  obtain ⟨T, rfl, bases, base, pairs, second⟩ := C.exists_weighs (G := {r ∈ G | (r.1, r.2 ∘ f.index) ∈ T₀.base}) T₀.bases T₀.pos spreads suits bounded k
    ((full _ P x k.toRealises).and (persists f C k.toRealises))
  refine ⟨T, ⟨f, same, pairs, fun m => (base.le m).2, fun p ne => ?_⟩, rfl, rfl, bases, base, W, suits, second⟩
  obtain ⟨⟨a, b, s⟩, -⟩ := second.fits p
  have e (j) : V.b j = W.b (f.index j) ∧ V.θ j = W.θ (f.index j) := ⟨(f.index.injective.extend_apply ..).symm, (f.index.injective.extend_apply ..).symm⟩
  have o (i) := mul_nonneg (W.mem i).1.le (abs_nonneg (W.b i * (T.place p).2 i))
  obtain ⟨q, eq⟩ := first.all (q := f.place (T.place p)) ⟨(base.le (T.mem_base p)).2, pairs.le (T.mem_pairs p)⟩
    ⟨a, b, by simpa only [e] using! s.comp_injective f.index.injective⟩ ne
  refine ⟨q, eq, ?_⟩
  rw [first.majorant_eq, second.majorant_eq, first.weak_eq, second.weak_eq, eq]
  refine ⟨add_le_add le_rfl ?_, add_le_add le_rfl ?_⟩ <;> simp only [e]
  exacts [tsum_comp_le_tsum_of_inj (s.of_nonneg_of_le o fun i => mul_le_of_le_one_left (abs_nonneg _) (W.mem i).2) o f.index.injective,
    tsum_comp_le_tsum_of_inj s (fun _ => abs_nonneg _) f.index.injective]

end Total
end FormsAsCovers.Summit
