import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NarrowFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.NearlyStableFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.ApproximateConjugacy

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {l : Filter ι} {H : P → ℝ} {E : ι → P → ℝ} {h : ι → (convex P).Convex} {A : ι → Native X}
  {Γ : ∀ i, Deg (h i) → (A i).Sub} {B : (P → ℝ) → Set X.self.Fn} {𝓣 : Finset ℝ} {δ : ℝ≥0} {τ : ℝ} {Φ : ℝ → ℝ → ∀ i, (A i).Sub}

local notation "𝔽" => X.self.Fn

abbrev along (A : Native X) (φ : 𝔽 →+* 𝔽) : Native X := { A with y := A.y.comp φ }

theorem lattice_along {A : Native X} {h : (convex P).Convex} {Γ : Deg h → _} (k : A.Lattice Γ) {φ : 𝔽 →+* 𝔽} (mem : ∀ D, ∀ s ∈ X.self.secs D, φ s ∈ X.self.secs D) :
    (along A φ).Lattice Γ :=
  ⟨fun _ _ s m => let ⟨t, n, e⟩ := mem _ _ ⟨s, m, rfl⟩; (k.maps t n).trans_eq congr(Submodule.comap (A.y $e) _), k.finite⟩

variable (B E h) in
structure IsBase : Prop where
  const (c : X.self.C) : emb _ _ c ∈ B 0
  copy (γ : 𝔖) {D} : ∀ s ∈ B D, γ • s ∈ B D
  mul {D D' s t} : s ∈ B D → t ∈ B D' → s * t ∈ B (D + D')
  mono : Monotone B
  le {D} : B D ⊆ X.self.secs D
  mem (i) : E i ∈ Set.Icc 0 (h i).1

variable (l H E A Γ B 𝓣 δ Φ) in
structure IsKept (F : Set X.F) (φ : ι → 𝔽 →+* 𝔽 := fun _ => .id _) : Prop where
  nonneg : ∀ t ∈ 𝓣, 0 ≤ t
  inside : ∀ t ∈ 𝓣, ∀ b ∈ 𝓣, ∃ c, Tendsto (fun i => 𝔤 (Φ t b i) (ray Γ c i)) l (𝓝 0)
  base : ∀ t ∈ 𝓣, ∀ b ∈ 𝓣, ∀ c ∈ 𝓣, b ≤ c → b = c ∨ t = b ∨ t = c → ∀ i, ∀ s ∈ B ((c - b) • E i), Φ t b i ≤ (Φ t c i).comap ((A i).y (φ i s))
  takes : ∀ r ∈ 𝓣, ∀ t ∈ 𝓣, ∀ b ∈ 𝓣, r ≤ t → b = r ∨ b = t → ∀ ε > 0, ∀ᶠ c in (X.self.nearby ((t - r) • H)).comap X.self.embed, c ∈ F →
    ∀ᶠ i in l, Within (A i) ε δ ((Φ r b i).map ((A i).y (φ i (X.self.embed c)))) (Φ t b i)

variable {φ : ι → X.self.Fn →+* X.self.Fn}

theorem IsRay.along (k : IsRay l H A Γ) (mem : ∀ i D, ∀ s ∈ X.self.secs D, φ i s ∈ X.self.secs D) : IsRay l H (fun i => along (A i) (φ i)) Γ :=
  ⟨k.1, k.2, k.3, fun i => lattice_along (k.4 i) (mem i), k.5⟩

namespace IsRay

variable {𝒰 : Ultrafilter ι} (k : IsRay 𝒰.1 H A Γ)

def letters (b : IsBase E h B) (q : ι → ℕ × ℕ) : Letters 𝒰 (A · |>.y) (ray Γ) where
  sec t := {z | 0 ≤ t ∧ (∃ c, mk₂ c ∈ secs X (t • H) ∧ Agree 𝒰.1 z (X.self.embed <| c <| q ·)) ∧
    ∀ (γ : ι → 𝔖) ⦃a b⦄, t + a < b → gap 𝒰 (image (A · |>.y) (fun i => γ i • z i) (ray Γ a)) (ray Γ b) = 0}
  base i t := {s | 0 ≤ t ∧ s ∈ B (t • E i)}
  e := X.self.embed.toRingHom.comp ((emb X.k X.F).toRingHom.comp (Transport.Toeplitz.nonempty_units X.k (Fin 2)).some)
  const m := by
    have e (c) : X.self.embed (emb X.k X.F c) = emb X.self.C 𝔽 _ := (emb_mk₂ fun _ => c).symm
    have mem (c) := Set.mem_of_eq_of_mem (e c) (Model.Over.emb_const_mem_sections (Y := X.self) _)
    exact ⟨⟨le_rfl, ⟨fun _ => _, (zero_smul ℝ H).symm ▸ const_mem _, .rfl⟩, fun γ _ _ l => gap_eq_zero fun i => Submodule.map_le_iff_le_comap.2
      (k.maps (Model.Over.smul_mem_sections_of_mem _ ((zero_smul ℝ H).symm ▸ mem _)) le_rfl (k.le i) l.le)⟩, fun i => ⟨le_rfl, Set.mem_of_eq_of_mem (e _) (b.mono (zero_smul ..).ge (b.const _))⟩⟩
  nonneg m := m.1
  mono _ _ l _ m := ⟨m.1.trans l, m.2.1.imp fun _ => .imp_left (sections_mono₂ (smul_le_smul_of_nonneg_right l k.large.nonneg) ·), fun γ _ _ _ => m.2.2 γ (by linarith)⟩
  add := fun {_ z w} ⟨p, ⟨c, m, e⟩, u⟩ ⟨_, ⟨c', m', e'⟩, v⟩ => ⟨p, ⟨c + c', map_add mk₂ c c' ▸ add_mem m m', by simpa using! e.add e'⟩, fun γ _ _ l => bot_unique <|
    le_trans (gap_mono (fun i => by simpa [image] using Submodule.map_add_le ..) le_rfl) ((gap_sup_le ..).trans (add_nonpos (u γ l).le (v γ l).le))⟩
  mul := fun {s t z w} ⟨p, ⟨c, m, e⟩, u⟩ ⟨q, ⟨c', m', e'⟩, v⟩ => ⟨add_nonneg p q, ⟨c * c', by rw [map_mul, add_smul]; exact mul_mem_sections₂ m m', by simpa using! e.mul e'⟩, fun γ a b l => by
    obtain ⟨x, l, r⟩ := exists_between (show t + a < b - s by linarith)
    simp only [image, Pi.mul_apply, smul_mul', map_mul, Module.End.mul_eq_comp, Submodule.map_comp, show ∀ f U, image (A · |>.y) f U = fun i => (U i).map ((A i).y (f i)) from fun _ _ => rfl]
    exact (gap_map ..).trans (bot_unique ((gap_triangle ..).trans (add_nonpos (v γ l).le ((gap_map ..).ge.trans (u γ (by linarith)).le))))⟩
  copy J := fun {_ z} ⟨p, ⟨c, m, e⟩, u⟩ => ⟨p, ⟨(move J <| c ·), move_mk₂ J c ▸ smul_mem_sections₃ _ m, by simpa only [op_move] using! e.map (moveHom J)⟩, fun γ => by
    choose g e using fun i => QuaternionForms.exists_move_eq J (z i)
    simpa only [e, smul_smul] using! u (γ * g)⟩
  base_mono i _ _ l _ m := ⟨m.1.trans l, b.mono (smul_le_smul_of_nonneg_right l (b.mem i).1) m.2⟩
  base_mul m n := ⟨add_nonneg m.1 n.1, b.mono (add_smul ..).ge (b.mul m.2 n.2)⟩
  base_copy _ _ _ _ m := ⟨m.1, b.copy _ _ m.2⟩
  swap i g x := by
    obtain ⟨_, ⟨u, rfl⟩, -, e⟩ := Serves.out (K := X.self.C) g ∅ x Set.countable_empty nofun
    have this (c) := And.intro (le_refl (0 : ℝ)) (b.mono (zero_smul ℝ (E i)).ge (b.const c))
    exact ⟨u.map (emb X.self.C 𝔽).toMonoidHom, this _, this _, e⟩
  exact _ m := k.maps (b.le m.2) m.1 (b.mem _).2 le_rfl
  keeps m l := by simpa using m.2.2 1 l
  bounded a := let ⟨_, l⟩ := k.bounded a; ne_top_of_le_ne_top (by simp) (le_of_tendsto (tendsto_gap ..) l)

end IsRay

variable (l) in
abbrev terms := ((𝓝[>] (0 : ℝ)).curry iteratedPairUltrafilter.1).curry l

section

variable (k : IsRay l H A Γ) (b : IsBase E h B) {𝒰 : Ultrafilter ((ℝ × ℕ × ℕ) × ι)} (le : 𝒰 ≤ terms l)
include le

theorem tendsto_level : Tendsto Prod.snd 𝒰.1 l := tendsto_snd.mono_left (le.trans curry_le_prod)

theorem tendsto_term : Tendsto (·.1.2) 𝒰.1 iteratedPairUltrafilter := (tendsto_snd.mono_left curry_le_prod).comp (tendsto_fst.mono_left (le.trans curry_le_prod))

abbrev IsRay.fixed := (k.comp (tendsto_level le)).letters (E := (E ·.2)) { b with mem := (b.mem ·.2) } (·.1.2)

theorem IsRay.exists_letter {t : ℝ} {c} (pos : 0 ≤ t) (m : mk₂ c ∈ X.self.secs (t • H)) :
    ∃ z ∈ (k.fixed b le).sec t, Agree 𝒰.1 z (X.self.embed <| c ·.1.2) ∧ (IsUnit (mk₂ c) → ∀ p, IsUnit (z p)) := by
  replace m : mk₂ c ∈ secs X (t • H) := let ⟨_, m, e⟩ := m; e ▸ fn_mem m
  have cv := Divisors.smul_mem pos k.nef
  obtain ⟨z, f, e, u⟩ := exists_fractions cv ((mk_mem_secs' cv).1 m)
  have lim := tendsto_fst.mono_left (le.trans curry_le_prod)
  exact ⟨(z ·.1), ⟨pos, ⟨c, m, e.comp lim⟩, fun γ _ _ l => ((k.comp (tendsto_level le)).keeps (fun ε p => (lim.eventually (f ε p)).mono fun i => .copy (γ i)) pos l).limsup_eq⟩,
    e.comp lim, fun o _ => u (by simpa only [norm_op, isUnit_iff_rank.1 o] using tendsto_mk₂ c) _⟩

theorem IsKept.isGrid (g : IsKept l H E A Γ B 𝓣 δ Φ .univ φ) (exact) : ((k.along (φ := φ) exact).fixed b le).IsGrid 𝓣 δ fun t b p => Φ t b p.2 := by
  refine ⟨g.nonneg, by simp, fun t x a y c z e i s m => g.base t x a y c z (sub_nonneg.1 m.1) e _ s m.2, fun t₀ o t x a y beside z mem => ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_⟩
  have lim := tendsto_level le
  obtain ⟨⟨r, u⟩, r', v⟩ := And.intro (g.inside t₀ o a y) (g.inside t x a y)
  obtain ⟨s, far, high⟩ := ((eventually_gt_atTop (t - t₀ + r)).and (eventually_ge_atTop (0 + r'))).exists
  obtain ⟨m, bound⟩ := k.bounded s
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (NNReal.coe_pos.2 p) m
  obtain ⟨c, sec, e⟩ := mem.2.1
  have takes : ∀ᶠ i in 𝒰.1, Within (A i.2) (η / 2) δ ((Φ t₀ a i.2).map ((A i.2).y (φ i.2 (X.self.embed (c i.1.2))))) (Φ t a i.2) := le <| eventually_curry_iff.2 <| eventually_curry_iff.2 <|
    .of_forall fun _ => ((tendsto_comap_iff.2 ((mk_mem_secs' (Divisors.smul_mem mem.1 k.nef)).1 sec)).eventually (g.takes t₀ o t x a y (sub_nonneg.1 mem.1) beside _ (half_pos q))).mono fun _ k => k trivial
  have keeps := (tendsto_gap ..).trans (congrArg 𝓝 (Letters.keeps _ mem far)).le
  refine (le_of_tendsto_of_tendsto (tendsto_gap ..) (((((u.comp lim).add keeps).add (v.comp lim)).add_const (ε : ℝ≥0∞)).const_add (δ : ℝ≥0∞)) ?_).trans_eq (by simp)
  filter_upwards [takes, Tendsto.eventually_le_const (half_pos q) e, lim.eventually bound] with i takes e bound
  refine ((takes.near (z := φ i.2 (z i)) (η := η / 2) (by rwa [← map_sub, norm_hom])).gauge_le ((k.lattice _).full _) bound).trans (add_le_add le_rfl (add_le_add_three ((Gauge.triangle ..).trans (add_le_add (Gauge.map_le ..) le_rfl))
    (Gauge.anti_right _ (k.mono (by linarith) _)) ?_))
  rw [add_halves, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul q.le, ENNReal.ofReal_le_coe]; linarith

end

variable (l H A τ) in
def IsJoint (Z : ∀ i, ℝ × ℝ → (A i).Sub) : Prop := ∀ (a : ℝ × ℝ) ⦃t θ⦄, 0 ≤ t → 0 < θ → a.1 + (t + θ) ≤ τ → ∀ ε > 0, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ σ : 𝔽ˣ, σ.1 ∈ X.self.secs (η • X.first) →
  ∃ U : ∀ i, (A i).Sub, (∀ᶠ i in l, 𝔤 (Z i a) (U i) ≤ ε) ∧ ∀ ⦃c f r⦄, f * σ.1 ∈ X.self.secs (t • H + η • X.first) → ‖X.self.embed c - f‖ < r → ∀ ε > 0,
    ∀ᶠ i in l, Within (A i) r ε ((U i).map ((A i).y (X.self.embed c))) (Z i (a.1 + (t + θ), a.2))

variable [l.NeBot]

set_option maxHeartbeats 800000 in
theorem IsKept.exists_slow (g : IsKept l H E A Γ B 𝓣 δ Φ .univ φ) (k : IsRay l H A Γ) (b : IsBase E h B) (exact : ∀ i D, ∀ s ∈ X.self.secs D, φ i s ∈ X.self.secs D)
    (pos : 0 < δ) (z : 0 ≤ τ) :
    ∃ (κ : Type) (𝓚 : Filter κ) (σ : κ → ι) (m : _) (Z : _), 𝓚.NeBot ∧ Tendsto σ 𝓚 l ∧
      letI A j := along (along (A (σ j)) (φ (σ j))) ev
      IsSlowFamily B H 𝓚 (E <| σ ·) (h <| σ ·) A τ m Z ∧ IsJoint 𝓚 H A τ Z ∧ (∀ j p, Z j p ≤ ray Γ (p.2 + (τ + 1)) (σ j)) ∧
      ∀ᶠ j in 𝓚, ∀ t ∈ 𝓣, 𝔤 (Φ t t (σ j) ⊓ ray Γ t (σ j)) (Z j (t, t)) ≤ 𝓣.card * δ + δ ∧ 𝔤 (Z j (t, t)) (Φ t t (σ j)) ≤ 𝓣.card * (δ + δ) + δ := by
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (terms l)
  obtain ⟨κ, 𝓚, Z, _, follows, slow⟩ := (g.isGrid k b le exact).exists_net (by positivity) z
  let k := k.along exact
  have snd : Tendsto Prod.snd (𝓚.curry 𝒰.1) 𝒰 := tendsto_snd.mono_left curry_le_prod
  have lim := (tendsto_level le).comp snd
  obtain ⟨m, bound⟩ := k.bounded (τ + 1 + (τ + (τ + 1)))
  have more {x : ℝ≥0∞} (fin : x ≠ ∞) : x < x + δ := ENNReal.lt_add_right fin (by positivity)
  have joint : IsJoint (𝓚.curry 𝒰.1) H (fun p => along (along (A p.2.2) (φ p.2.2)) ev) τ fun p a => Z p.1 a p.2 := fun a t θ pt pθ top ε pε => ?_
  refine ⟨_, 𝓚.curry 𝒰.1, (·.2.2), m, fun p a => Z p.1 a p.2, inferInstance, lim, ⟨z, fun p _ _ l => (follows p.1).mono l p.2, fun p a c => ?_,
    (lim.eventually bound).mono fun p l => ?_, .of_forall fun p a x e c _ _ q l _ s m => ?_, fun {a t θ} pa pt pθ top ε pε => ?_⟩,
    joint, fun j p => (follows j.1).le p j.2, eventually_curry_iff.2 (.of_forall fun j =>
      𝓣.eventually_all.2 fun t m => ((tendsto_gap ..).eventually_le_const (((follows j).long t m).trans_lt (more (by finiteness)))).and
        ((tendsto_gap ..).eventually_le_const (((follows j).short t m).trans_lt (more (by finiteness)))))⟩
  · simpa using! (follows p.1).base (i := p.2) a.1 a.2 ⟨le_rfl, b.mono (zero_smul ..).ge (b.const c)⟩
  · exact ⟨fun D => Γ _ (D + (τ + (τ + 1)) • (convex P).polar _), lattice_along ⟨fun _ _ s m => (k.lattice _).maps s (by simpa using m), fun _ => (k.lattice _).finite _⟩
      fun _ _ => Model.Over.move_mem_sections_of_mem _, by simpa using (follows p.1).le (τ, τ) p.2, by simpa only [← add_smul, ENNReal.ofReal_coe_nnreal] using! l⟩
  · exact Gauge.eq_zero _ ((Submodule.map_le_iff_le_comap.2 ((follows p.1).base a x ⟨q.le, m⟩)).trans ((follows p.1).mono (Prod.mk_le_mk.2 ⟨le_rfl, by linarith⟩) p.2))
  · have half := ENNReal.half_pos (ENNReal.ofReal_pos.2 pε).ne'
    obtain ⟨η, joint, q, tiny⟩ := ((joint a pt pθ top.1 _ half).and (Ioo_mem_nhdsGT (half_pos pε))).exists
    refine ⟨η, q, fun c near => ?_⟩
    obtain ⟨f, ⟨σ, den, num⟩, near⟩ := exists_fraction q near
    obtain ⟨U, large, takes⟩ := joint σ den
    filter_upwards [large, takes (r := ε) num (near.trans_lt (by linarith)) _ half] with p large ⟨w, share, into⟩
    have up := (follows p.1).mono (show (a.1 + (t + θ), a.2) ≤ a + (t + θ, θ) from ⟨le_rfl, le_add_of_nonneg_right pθ.le⟩) p.2
    refine ⟨w, share, (Gauge.anti_right _ (sup_le_sup_right up _)).trans ?_⟩
    rw [← ENNReal.add_halves (.ofReal ε)]
    exact le_trans (Gauge.triangle ..) (add_le_add ((Gauge.map_le ..).trans large) into)
  obtain ⟨m, bound⟩ := k.bounded (a.2 + (τ + 1))
  obtain ⟨n, many⟩ := ENNReal.exists_nat_mul_gt (b := m) pε.ne' (by simp)
  obtain ⟨e, pe, small⟩ := exists_pos_mul_lt pθ (n + 1)
  refine (eventually_narrow (X := X) k.large pe).mono fun η ⟨q, narrow⟩ σ den => ?_
  obtain ⟨x, ex⟩ := mk₂_surjective σ.1
  obtain ⟨u, mu, eu, unit⟩ := k.exists_letter b le pe.le (ex ▸ mem_sections_of_le₂ narrow den)
  have mono {j i p q} (l : p ≤ q) := (follows j).mono (Prod.mk_le_mk.2 ⟨l, le_refl a.2⟩) i
  refine ⟨fun p => (Z p.1 (n * e + a.1, a.2) p.2).map ((A p.2.2).y (φ p.2.2 (ev (u p.2)))), ?_, fun c f r num near ε pε => ?_⟩
  · have steps := (tendsto_finsetSum (.range n) fun j o => slow (a := j * e + a.1) a.2 u mu (by grw [Finset.mem_range_le o]; linarith)).const_add (m : ℝ≥0∞)
    filter_upwards [lim.eventually bound, steps.eventually_lt_const (many.trans_le' (by simp))] with ⟨j, i⟩ bound steps
    simpa using gauge_foot (G := 𝔤) (U := fun r => Z j (r * e + a.1, a.2) i) (fun _ _ _ => mono (by gcongr)) ((unit (ex ▸ σ.isUnit) i).map (along (along (A i.2) (φ i.2)) ev).y)
      (steps.trans_le' (add_le_add ((Gauge.mono_left _ ((follows j).le _ i)).trans bound) (Finset.sum_le_sum fun r _ => Gauge.anti_right _ (mono (by push_cast; linarith)))))
  obtain ⟨y, ey⟩ := mk₂_surjective (R := X.F) (f * σ.1)
  obtain ⟨v, mv, ew, -⟩ := k.exists_letter b le (c := y) (add_nonneg pt pe.le) (ey ▸ mem_sections_of_le₂ (by grw [narrow, add_smul]) num)
  have close := ((Agree.rfl (a := fun _ => X.self.embed c)).mul eu).eventually (ε := r) ew (((tendsto_mk₂ ((fun _ => c) * x - y)).comp (tendsto_term le)).congr fun _ => by
    rw [← map_mul, ← map_sub, norm_op]; rfl) (by grw [map_sub, map_mul, ex, ey, ← sub_mul, OpField.rank_mul_le_left]; exact near)
  filter_upwards [snd.eventually close, (slow (a := n * e + a.1) a.2 v mv (by linarith)).eventually_le_const pε] with ⟨j, i⟩ close last
  simpa only [zero_add, map_mul, Module.End.mul_eq_comp, Submodule.map_comp] using! Within.near (A := along (along (A i.2) (φ i.2)) ev) (ε := 0) (W := Z j (a.1 + (t + θ), a.2) i) close
    ⟨0, by simp, (Gauge.anti_right _ (le_sup_of_le_left (mono (by linarith)))).trans last⟩

end FormsAsCovers.Summit.Robustness.Compare
