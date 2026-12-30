import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Ranks
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedFunctions
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.SeparatingForms
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Defs

noncomputable section
namespace SteinbergForms.Canonical.Sequence.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Topology Finset Lifting Sections
open SteinbergRankThree (Bop)
open Filling.Divisor (std deg)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I ι : Type} [Countable I] [Fintype ι] [Nonempty ι] {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)]
  {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit) {D E F : Filling.Divisor n} {m : Fin 2 → ℝ} {c : Fin 2 → Fin n} {ε : ℝ}

theorem std_le {a b} (l : a ≤ b) : std n a ≤ std n b := sub_nonneg.1 (map_sub (std n) b a ▸ Divisor.std_nonneg (sub_nonneg.2 l))

section
variable {A : ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} {u : 𝒴.Fun} {p : ∀ i, ι → (𝒴.Y i).Pt → Bop (K i)} {v : L.Pt → Bop V.K} {q : ι → L.Pt → Bop V.K} {a b : 𝒴.Fun} {f g : L.Pt → Bop V.K}

variable (D a f) in
structure Bound : Prop where
  deep : ∃ t, ∀ i, (𝒴.Y i).gauss.Vanishes D (t * M i) (a i)
  off (i) : Off L.sites (a i)
  mem : f ∈ L.forms D
  clear : Off L.sites f
  goes : ∀ᶠ x in L.gauss.mean.ae, Goes V (fun i => a i (L.pt x i)) (f x)

variable (A m c ε u p v q) in
structure Splitting : Prop where
  den : L.Bound (ε • std n 1) u v
  num (o) : L.Bound (.corner m c + ε • std n 1) (p · o) (q o)
  fibres : ∀ᶠ i in 𝒰, (𝒴.Y i).Splitting (fun _ => A i) (.corner m c) ε (u i) (p i)
  limit : L.toFibre.Splitting (fun _ x => V.lim fun i => A i (L.pt x i)) (.corner m c) ε v q
  integral : L.gauss.Integral (ε • std n 1) v

omit [Countable I] in
theorem height_corner {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K) : Y.gauss.height (.corner m c) = 0 := by simp [Divisor.corner, Canonical.Limit.height_single]

omit [Countable I] in
theorem exists_bound {t} (z : ∀ i, (𝒴.Y i).gauss.height D = 0) (h : ∀ i, (𝒴.Y i).gauss.Vanishes D (t * M i) (a i) ∧ Off L.sites (a i)) : ∃ f, L.Bound D a f :=
  (L.exists_form (.of_mem (t := t) (h · |>.1.1) fun i => (h i).1.ae.mono fun _ l => Bop.deep_iff.2 (by simpa [z] using l)) (h · |>.2)).imp fun _ k =>
    ⟨⟨t, (h · |>.1)⟩, (h · |>.2), k.1, k.2.1, L.gauss.ae_le k.2.2⟩

theorem widen {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {t a} (h : Y.gauss.Vanishes D t a) (l : D ≤ E) (e : Y.gauss.height D = Y.gauss.height E) : Y.gauss.Vanishes E t a :=
  (Y.gauss.vanishes_iff_ae (Y.forms_mono l h.1)).2 (e ▸ h.ae)

theorem excess_lim_le_of_tendsto {X Z : ∀ i, (K i).Sub Unit} {r} (t : Tendsto (fun i => exc (X i) (Z i)) 𝒰 (𝓝 r)) : exc (V.lim X) (V.lim Z) ≤ r :=
  (V.point.excess_spec_le ..).trans (tendsto_nhds_unique (tendsto_exc_ultralimit ..) t).le

theorem exists_splitting (big : Tendsto M 𝒰 atTop) (pε : 0 < ε) {S} (count : S.Countable) (apart : Disjoint S L.sites) (on : ∀ i y, On S (A i y)) {t θ} (pθ : 0 < θ)
    (h : ∀ᶠ i in 𝒰, ∃ (u : _) (p : ι → _), (𝒴.Y i).Splitting (fun _ => A i) (.corner m c) ε u p ∧ Map.Flat (𝒴.Y i) θ ε u ∧
      ∀ o, (𝒴.Y i).gauss.Vanishes (.corner m c + ε • std n 1) (-(t * M i) - 2) (p o)) : ∃ (u : _) (p : ∀ _, ι → _) (v q : _), L.Splitting m c (2 * ε) A u p v q := by
  have le : ε ≤ 2 * ε := by linarith
  obtain ⟨N, most, H⟩ := (h.and ((big.eventually_ge_atTop θ).and (big.eventually_ge_atTop 1))).exists_mem
  have this (i) : ∃ (u : _) (p : ι → _), ((𝒴.Y i).gauss.Vanishes ((2 * ε) • std n 1) (0 * M i) u ∧ Off L.sites u) ∧
      (∀ o, (𝒴.Y i).gauss.Vanishes (.corner m c + (2 * ε) • std n 1) ((-t - 2) * M i) (p o) ∧ Off L.sites (p o)) ∧
        (i ∈ N →
          (𝒴.Y i).Splitting (fun _ => A i) (.corner m c) ε u p ∧ (1 - ε) * M i ≤ (𝒴.Y i).gauss.length 0 (M i) u) := by
    by_cases k : i ∈ N; swap
    · exact ⟨0, 0, ⟨.zero, .zero⟩, fun _ => ⟨.zero, .zero⟩, (absurd · k)⟩
    obtain ⟨⟨u, p, s, f, d⟩, a, b⟩ := H i k
    obtain ⟨U, cU, k⟩ := (𝒴.Y i).exists_sites (a := Option.elim' u p) (Option.rec ⟨_, s.narrow.mem⟩ fun o => ⟨_, s.mem o⟩)
    obtain ⟨g, fix, e⟩ := exists_perm_disjoint count cU L.countable apart.symm
    have off (o) : Off L.sites (g • Option.elim' u p o) := fun y => ((k o y).perm g).mono e.subset_compl_left
    exact ⟨g • u, (g • p ·), ⟨widen ((f.integral.vanishes.perm g).mono (by simp)) (Divisor.smul_std_le le) (by simp [Fibre.height_standard]), off none⟩,
      fun o => ⟨widen (((d o).perm g).mono (by linarith)) (add_le_add le_rfl (Divisor.smul_std_le le)) (by simp [Fibre.height_standard]), off (some o)⟩,
      fun _ => ⟨s.moved fun _ y => On.fixed (on i y) fix, by simpa [Frames.List.depth, Fibre.height_standard] using (f.mono pθ a).long⟩⟩
  choose u p hu hp good using this
  replace good := Filter.mem_of_superset most good
  obtain ⟨v, den⟩ := L.exists_bound (by simp [Fibre.height_standard]) hu
  choose q num using fun o => L.exists_bound (by simp [Fibre.height_standard, height_corner]) (hp · o)
  have rank : 1 - ε ≤ L.gauss.rank v := (ge_of_tendsto (L.tendsto_length den.goes 0 1) (Eventually.mono good fun i h => by
    simpa [le_div_iff₀ (𝒴.scaled.pos i)] using h.2)).trans (Weight.mono _ fun x => by simpa [Bop.lattice] using! FilledFibreForms.len_inf_ball_le (v x).lattice 0 1)
  have bdd {i} (X Z : (K i).Sub Unit) : |exc X Z| ≤ 1 := (abs_of_nonneg (exc_nonneg ..)).trans_le ((excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp)))
  refine ⟨u, p, v, q, den, num, Eventually.mono good fun _ h => h.1.mono le_rfl le, ⟨⟨den.mem, by linarith⟩, (num · |>.mem), fun o => le.trans' ?_, ?_⟩,
    ((L.gauss.vanishes_iff_ae (t := 0) den.mem).2 ?_).integral⟩
  · refine L.mean_le (fun _ _ => bdd ..) ((num o).goes.mono fun x g r t => (excess_mono₃ ?_ le_rfl).trans (excess_lim_le_of_tendsto t)) (Eventually.mono good fun _ h => h.1.into o)
    simpa using Tends.image_le g fun _ => ⊤
  · suffices (L.gauss.mean fun x => exc ((Bop.val (v x)).preimage (V.lim fun i => A i (L.pt x i))) (Bop.val (v x - ∑ o, q o x)).ker + ((v x).rank - 1)) ≤ ε by
      simp only [sup_const univ_nonempty]; rw [Weight.map_add, Weight.map_sub] at this; simp [Frames.List.rank, -map_sub] at this rank ⊢; linarith
    refine L.mean_le (fun _ _ => bdd ..) ?_ (Eventually.mono good fun _ h => h.1.fixes)
    filter_upwards [den.goes, eventually_all.2 (num · |>.goes)] with x g k r t
    simp only [sup_const univ_nonempty] at t
    have pre {a b} (g : Goes V a b) (X : ∀ i, (K i).Sub Unit) : (V.lim fun i => (Bop.val (a i)).preimage (X i)) ≤ (Bop.val b).preimage (V.lim X) :=
      Lin.Map.image_le_iff.1 ((Tends.image_le g _).trans (V.lim_mono (.of_forall fun _ => Lin.Map.image_le_iff.2 le_rfl)))
    have ker := pre (g.sub (Goes.sum univ k) : Goes V (_ - _) (_ - _)) fun _ => ⊥
    generalize hX : (fun i => A i (L.pt x i)) = X
    simp only [show ∀ i, A i (L.pt x i) = X i from congrFun hX] at t
    have lo := le_of_tendsto_of_tendsto' (V.tendsto_rk X) (V.tendsto_rk fun i => (Bop.val (u i (L.pt x i))).preimage (X i)) fun i => by
      have := (Bop.val (u i (L.pt x i))).excess_preimage_le₄ ⊤ (X i); simp [exc] at this; linarith
    have hi := (Bop.val (v x)).excess_preimage_le₄ (V.lim X) ⊥
    grw [excess_triangle₄ _ (V.lim fun i => (Bop.val (u i (L.pt x i))).preimage (X i)), ← excess_lim_le_of_tendsto (V := V) t, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (pre g X), ← lo]
    rw [exc, sup_eq_left.2 (by gcongr; exact bot_le)] at hi
    have e := excess_mono₃ (le_refl (V.lim fun i => (Bop.val (u i (L.pt x i))).preimage (X i))) ker
    have r : (v x).rank = 1 - rk (Bop.val (v x)).ker := by simp [Bop.rank, Lin.Map.rk_image, exc]
    simp only [V.lim_bot, Pi.sub_apply, Finset.sum_apply, Lin.Map.ker, excess_bot₂] at e r hi ⊢; linarith
  filter_upwards [den.goes, L.ae_of fun i => (hu i).1.ae] with x g d using Tends.act_le 𝒴.scaled g (by simpa [Fibre.height_standard] using! d)

variable {L}

theorem Bound.rk_le {α : Type} [Fintype α] {D : α → Filling.Divisor n} {a : α → 𝒴.Fun} {f : α → _} (h : ∀ k, L.Bound (E - D k) (a k) (f k))
    (z : ∀ k i, (𝒴.Y i).gauss.height (E - D k) = 0) (pos : 0 < ε) :
    ∀ᶠ i in 𝒰, rk (univ.sup fun k => (L.act (D k) E (f k)).range) - ε ≤ rk (univ.sup fun k => ((𝒴.Y i).act (D k) E (a k i)).range) := by
  have t (k) := (h k).deep.elim fun _ d => L.tends_act (z k) (fun i => ⟨d i, (h k).off i⟩) ⟨(h k).mem, (h k).clear⟩ (h k).goes
  have cast {K : Lin} [Tensor K] {d e : Filling.Divisor n → ℕ} (h : d = e) (f : ∀ k, K.Map (Fin (d (D k))) (Fin (d E))) :
      rk (univ.sup fun k => (h ▸ f k : K.Map (Fin (e (D k))) (Fin (e E))).range) = rk (univ.sup fun k => (f k).range) := by subst h; rfl
  refine ((V.tendsto_rk _).congr fun i => cast (L.dim_eq i) fun k => (𝒴.Y i).act (D k) E (a k i)).eventually_const_le ((sub_lt_self _ pos).trans_le (rk_mono (Finset.sup_le fun k m => ?_)))
  exact le_trans (by simp) ((Tends.image_le (t k) fun _ => ⊤).trans (V.lim_mono (.of_forall fun _ => le_sup_of_le m le_rfl)))

theorem Splitting.bound (h : L.Splitting m 0 ε A u p v q) (z : 0 ≤ m) (l : ε ≤ 2) {e} (wide : m + 2 ≤ e) (t) :
    L.Bound (std n e) (fun i => pw (t * M i) * (u i - ∑ o, p i o)) (pw t * (v - ∑ o, q o)) := by
  have le := corner_le (n := n) z l (std_le wide)
  obtain ⟨r, a⟩ := h.den.deep
  choose s b using (h.num · |>.deep)
  obtain ⟨x, lr, ls⟩ := ((eventually_le_atBot r).and (eventually_all.2 (eventually_le_atBot <| s ·))).exists
  refine ⟨⟨t + x, fun i => ?_⟩, fun i => .mul .pw ((h.den.off i).sub (.sum fun o _ => (h.num o).off i)),
    L.mul_mem' (L.const_mem _) (sub_mem (L.forms_mono le.1 h.den.mem) (sum_mem fun o _ => L.forms_mono le.2 (h.num o).mem)) (zero_add _),
    .mul .pw (h.den.clear.sub (.sum fun o _ => (h.num o).clear)), ?_⟩
  · have := 𝒴.scaled.pos i
    rw [add_mul]
    exact ((widen ((a i).mono (by gcongr)) le.1 (by simp [Fibre.height_standard])).sub
      (.sum fun o _ => widen ((b o i).mono (by gcongr; exact ls o)) le.2 (by simp [Fibre.height_standard, height_corner]))).vanishes_power_mul _
  filter_upwards [h.den.goes, eventually_all.2 (h.num · |>.goes)] with x g k
  simpa only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Pi.mul_def] using (Goes.power 𝒴.scaled t).mul (g.sub (Goes.sum univ k) : Goes V (_ - _) (_ - _))

end

variable {l : Filter ℕ} [Unbounded l] {A : ℕ → ∀ i, (𝒴.Y i).Pt → (K i).Sub Unit} {q W : ℕ} [NeZero q] {Z : ∀ i, (𝒴.Y i).Pt → Bool} {r : ℝ} {d e : Fin 2 → ℝ}
  [∀ i, HasRationals (K i)] [HasRationals V.K]

set_option maxHeartbeats 800000 in
theorem presents (big : Tendsto M 𝒰 atTop) (nonneg : 0 ≤ m) (source : n ^ 3 • m ≤ d) (target : m + 2 ≤ e)
    (on : ∀ k, ∃ S : Set Site, S.Countable ∧ Disjoint S L.sites ∧ ∀ i y, On S (A k i y))
    (split : ∀ c, ∀ ε > 0, ∀ᶠ k in l, ∃ t, ∃ θ > 0, ∀ᶠ i in 𝒰, ∃ (u : _) (p : ι → _), (𝒴.Y i).Splitting (fun _ => A k i) (.corner m c) ε u p ∧ Map.Flat (𝒴.Y i) θ ε u ∧
      ∀ o, (𝒴.Y i).gauss.Vanishes (.corner m c + ε • std n 1) (-(t * M i) - 2) (p o))
    (far : ∀ S : Set Site, S.Countable → L.sites ⊆ S → Nonempty (L.Far Z q W r S))
    (pres : Presented q (std n d) F (l.curry (𝒰 : Filter I)) (𝒴.Y ·.2) (Z ·.2) fun j => A j.1 j.2) (U) {δ} (pδ : 0 < δ) (pε : 0 < ε) :
    ∀ᶠ k in l, ∃ (S : _) (G : L.Far Z q W r S) (b : L.Arrow S) (u : _),
      (b.source = std n d ∧ b.target = std n (d + e) ∧ L.Integral (std n e) b.form ∧ (G.image b).defect U ≤ δ) ∧
        (L.CutsOut (fun x => V.lim fun i => A k i (L.pt x i)) δ u b.form ∧ L.gauss.Integral (δ • std n 1) u) ∧
          ∀ᶠ i in 𝒰, |L.unit * (𝒴.Y i).far q (std n d) F (A k i) (Z i) - (G.image b).number G.number| ≤ ε := by
  have diff : std n (d + e) - std n d = std n e := by simp
  have wide := (std_le (n := n) target).trans diff.ge
  rw [← Divisor.deg_std (n := n) d] at source
  obtain ⟨η, lim, H⟩ := exists_errors (l := l) (p := fun k η => ∀ c, ∃ (u : _) (p : ∀ _, ι → _) (v q : _), L.Splitting m c (2 * min η 1) (A k) u p v q)
    (fun η z => (eventually_all.2 (split · _ (lt_min z one_pos))).mono fun k h c => let ⟨_, a, b, o⟩ := on k; let ⟨_, _, p, h⟩ := h c
      L.exists_splitting big (lt_min z one_pos) a b o p h) fun k c => let ⟨_, a, b, o⟩ := on k
    L.exists_splitting big (by simp) a b o (t := 0) one_pos <| .of_forall fun i => ⟨0, 0, ⟨⟨zero_mem _, by simpa using (𝒴.Y i).gauss.rank_nonneg 0⟩, fun _ => zero_mem _, by simp [exc],
      Weight.le_const _ fun _ => (excess_le_rk₂ ..).trans ((rk_mono le_top).trans (by simp))⟩, ⟨.zero, by simpa [Frames.List.depth] using (𝒴.Y i).gauss.length_nonneg ..⟩, fun _ => .zero⟩
  obtain ⟨η, lim, small, H⟩ : ∃ η : ℕ → ℝ, Tendsto η l (𝓝 0) ∧ (∀ k, η k ∈ Set.Ioc 0 2) ∧ ∀ k c, ∃ (u : _) (p : ∀ _, ι → _) (v q : _), L.Splitting m c (η k) (A k) u p v q :=
    ⟨_, by simpa using (lim.min (tendsto_const_nhds (x := 1))).const_mul 2, fun k => by simpa using (H k).1, (H · |>.2)⟩
  choose u p v s H using H
  have top : Splitters m l (fun _ => L.toFibre) _ η v s := ⟨nonneg, lim, small, (H · · |>.limit), fun k c => ⟨(H k c).den.clear, ((H k c).num · |>.clear)⟩⟩
  have bound (k) := (H k 0).bound nonneg (small k).2 target
  choose t int using fun k => show ∃ t, L.gauss.Integral (std n e) (pw t * (v k 0 - ∑ o, s k 0 o)) from
    have le := corner_le (n := n) nonneg (small k).2 (std_le target)
    let ⟨t, h⟩ := L.gauss.exists_vanishes (sub_mem (L.forms_mono le.1 (H k 0).den.mem) (sum_mem fun o _ => L.forms_mono le.2 ((H k 0).num o).mem))
    ⟨-t, ((h.vanishes_power_mul (-t)).mono (by simp)).integral⟩
  replace bound (k) := bound k (t k)
  choose S count o using fun k => L.exists_sites (a := fun _ : Unit => _) fun _ => ⟨_, (bound k).mem⟩
  choose R cR oR using fun k i => (𝒴.Y i).exists_sites (a := fun _ : Unit => _) fun _ => ⟨_, ((bound k).deep.choose_spec i).1⟩
  have G (k) := (far (L.sites ∪ (S k ∪ ⋃ i, R k i)) (L.countable.union ((count k).union (Set.countable_iUnion (cR k)))) Set.subset_union_left).some
  let b (k) : L.Arrow (L.sites ∪ (S k ∪ ⋃ i, R k i)) :=
    ⟨std n d, std n (d + e), _, diff ▸ (bound k).mem, (bound k).clear, fun y => (o k () y).mono fun _ h => .inr (.inl h)⟩
  have reg (U) : Tendsto (fun k => ((G k).image (b k)).defect U) l (𝓝 0) := (Asymptotics.isLittleO_const_iff L.unit_pos.ne').1 <|
    Sections.regular ⟨nonneg, fun k => (on k).imp fun _ h => ⟨h.1, h.2.1, fun _ x => V.on_lim (.of_forall fun i => h.2.2 i _)⟩, fun c _ z => (lim.eventually_le_const z).mono fun k l =>
      ⟨_, _, (H k c).limit.mono le_rfl l⟩⟩ (top.presents wide t) source (G · |>.toGauge) (b · |>.on) U
  let Λ := {j : ℕ × I // ∀ c, (𝒴.Y j.2).Splitting (fun _ => A j.1 j.2) (.corner m c) (η j.1) (u j.1 c j.2) (p j.1 c j.2)}
  let l' : Filter Λ := (l.curry (𝒰 : Filter I)).comap (·.1)
  have fst : Tendsto (·.1.1) l' l := Tendsto.comp (g := Prod.fst) (tendsto_fst.mono_left curry_le_prod) tendsto_comap
  have : Unbounded l' := let ⟨f, h⟩ := ‹Unbounded l›; ⟨_, h.comp fst⟩
  have low : Splitters m l' (𝒴.Y ·.1.2) _ (η ·.1.1) (fun j c => u j.1.1 c j.1.2) fun j c => p j.1.1 c j.1.2 := ⟨nonneg, lim.comp fst, fun _ => small _, (·.2), fun j c =>
    have sub := (Set.subset_iUnion (𝒴.Y · |>.sites) j.1.2).trans L.sites_eq.ge
    ⟨((H _ c).den.off _).mono sub, fun o => (((H _ c).num o).off _).mono sub⟩⟩
  have fib := (pres.comp (f := fun j : Λ => j.1) tendsto_comap).tendsto (low.presents wide fun j => t j.1.1 * M j.1.2) (by simp [total, sup_const univ_nonempty, tendsto_const_nhds])
  have up (x : Fin 2 → ℕ) : std n (m + 2) ≤ std n (d + e) + .hodge n x - (std n d + .hodge n x) ∧ n ^ 3 • m ≤ Divisor.deg (std n d + .hodge n x) :=
    ⟨by rwa [add_sub_add_right_eq_sub], source.trans fun k => by simp [Divisor.hodge]⟩
  have hi (x) := (Asymptotics.isLittleO_const_iff L.unit_pos.ne').1 (top.rank_add (up x).1 (up x).2 t)
  have lo (x) := low.rank_add (up x).1 (up x).2 fun j => t j.1.1 * M j.1.2
  simp only [𝒴.unit_eq, ← L.unit_eq, Asymptotics.isLittleO_const_iff L.unit_pos.ne'] at lo
  have pu := L.unit_pos
  obtain ⟨γ, pγ, sum⟩ := exists_pos_mul_lt pε (L.unit + W * (1 + L.unit + #(Nets.window (Fin 2) W) * 3) + 1)
  have ev {α : Type} {l : Filter α} {f : α → ℝ} (h : Tendsto f l (𝓝 0)) : ∀ᶠ j in l, |f j| ≤ γ := h.abs.eventually_le_const (by simpa)
  filter_upwards [eventually_curry_iff.1 (eventually_comap.1 (((ev fib.2).and (ev (fib.1 W))).and ((Nets.window _ W).eventually_all.2 fun x _ => ev (lo x)))), ev (reg W),
    (Nets.window _ W).eventually_all.2 fun x _ => ev (hi x), (reg U).eventually_le_const pδ, (lim.const_mul (Fintype.card ι + 1 : ℝ)).eventually_le_const (by simpa using pδ)]
    with k fib defect hi reg narrow
  have cut := (H k 0).limit.cutsOut (small k).1.le (H k 0).den.clear (t k)
  simp only [sup_const univ_nonempty] at cut
  refine ⟨_, G k, b k, _, ⟨rfl, rfl, Fibre.integral_iff.1 (int k), reg⟩, ⟨⟨cut.narrow.mono narrow, cut.off, cut.near.trans narrow⟩, (widen (H k 0).integral.vanishes
    (Divisor.smul_std_le ((le_mul_of_one_le_left (small k).1.le (by simp)).trans narrow)) (by simp [Fibre.height_standard])).integral⟩, ?_⟩
  obtain ⟨τ, deep⟩ := (bound k).deep
  have near := (G k).near _ (b k) τ (fun i => ⟨by simp [b, Fibre.height_standard], diff ▸ deep i, (bound k).off i,
    fun y => (oR k i () y).mono fun _ h => .inr (.inr (Set.mem_iUnion_of_mem i h)), (pres.cut (k, i)).nonempty_imageMeasurementData
      ⟨diff ▸ (deep i).1, ((bound k).off i).mono ((Set.subset_iUnion (𝒴.Y · |>.sites) i).trans L.sites_eq.ge)⟩⟩) (bound k).goes γ pγ
  have r₁ (x) := Bound.rk_le (α := Unit) (L := L) (E := std n (d + e) + .hodge n x) (D := fun _ => std n d + .hodge n x)
    (fun _ => by rw [add_sub_add_right_eq_sub, diff]; exact bound k) (by simp [Fibre.height_standard]) pγ
  have r₂ (x) := Bound.rk_le (α := _ × ι) (L := L) (E := std n d + .hodge n x) (D := fun c => std n d + .hodge n x - .corner m c.1 - η k • std n 1)
    (a := fun c i => p k c.1 i c.2) (f := fun c => s k c.1 c.2) (fun c => by rw [sub_sub, sub_sub_cancel]; exact (H k c.1).num c.2)
    (by simp [Fibre.height_standard, height_corner]) pγ
  filter_upwards [fib, eventually_all.2 (H k · |>.fibres), near, (Nets.window _ W).eventually_all.2 fun x _ => (r₁ x).and (r₂ x)] with i fib good near ranks
  obtain ⟨⟨number, bad⟩, lo⟩ := fib ⟨(k, i), good⟩ rfl
  grw [(le_abs_self _).trans defect, show Fibre.defect .. ≤ γ from (le_abs_self _).trans bad, sum_le_sum (g := fun _ => 3 * γ) fun x w => by
    have a := abs_le.1 (lo x w); have b := abs_le.1 (hi x w); have c := ranks x w
    simp only [sup_const univ_nonempty, images] at a b c
    exact abs_le.2 ⟨by dsimp only [Fibre.Arrow.map]; linarith, by dsimp only [Fibre.Arrow.map]; linarith⟩] at near
  grw [abs_sub_le _ (L.unit * (𝒴.Y i).number (Z i) q (b k).source (b k).target _), near, ← mul_sub, abs_mul, abs_sub_comm, abs_of_pos pu, show |_| ≤ γ from number]
  simp only [sum_const, nsmul_eq_mul]; linarith

end SteinbergForms.Canonical.Sequence.Limit
