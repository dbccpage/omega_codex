import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.LatticeRigidity

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology
open scoped ENNReal NNReal

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {R : Set Site}

theorem rk_prod_tens {L : Lin} [Ranked L] (X : L.Sub ι) (Y : L.Sub κ) (Z : L.Sub μ) : rk ((X.prod Y).tens Z) = rk (X.tens Z) + rk (Y.tens Z) := by
  rw [← rk_prod, ← rk_reindex (.sumProdDistrib ι κ μ)]; congr 1; ext; simp [forall_and, and_and_and_comm]

theorem rk_comap_inl_add_map_snd {L : Lin} [Ranked L] (Y : L.Sub (ι ⊕ κ)) : rk (Y.comap .inl) + rk (Y.map .snd) = rk Y := by
  rw [← rk_exact .snd Y, ← rk_map_eq (f := (.inl : Mat ι (ι ⊕ κ))) (by simp [funext_iff]), ← top_inf_eq (Y.comap _), map_inf_comap, inf_comm]
  congr 3; ext v
  exact ⟨by rintro ⟨x, -, rfl⟩; simp [funext_iff], fun m => ⟨fun i => v (.inl i), trivial, by simp_all [funext_iff]⟩⟩

theorem degenerate (a : K.Map ι κ) (b : K.Map ι ν) (Z : K.Res.Sub μ) {z : ℝ}
    (h : ∀ s, rk ((red (a.pair ((scalarMap s).comp b)).range).tens Z) ≤ rk (a.pair ((scalarMap s).comp b)).range * z) :
    rk ((red (a.image b.ker)).tens Z) + rk ((red b.range).tens Z) ≤ (rk (a.image b.ker) + rk b.range) * z := by
  let N := (sub.onMap b).image ((sub.onMap a).preimage (ball 1))
  have back {ι κ : Type} [Finite ι] [Finite κ] (a : K.Map ι κ) : span.onMap (sub.onMap a) = a :=
    Lin.Map.graph_injective (by rw [← Hom.map_graph, ← Hom.map_graph, span_sub])
  have lim := tendsto_lead_red N
  rw [show span N = b.range by simp [N, back]] at lim
  have c : Continuous fun A : K.Res.Sub ν => rk ((red (a.image b.ker)).tens Z) + rk (A.tens Z) := by fun_prop
  refine le_of_tendsto' ((c.tendsto _).comp lim) fun t => ?_
  replace h := h (-t)
  set Y := (a.pair ((scalarMap (-t)).comp b)).range
  have e₁ : Y.comap .inl = a.image b.ker := by
    ext; simp [Y, Sum.elim_eq_iff, map_eq_zero_iff _ (scalarMap_bijective _).1, and_comm]
  have e₂ : Y.map .snd = b.range := by
    rw [← image_scalarMap (-t) b.range]; ext; simp [Y, -image_scalarMap]
  rw [← rk_comap_inl_add_map_snd Y, e₁, e₂] at h
  refine le_trans ?_ h
  rw [Function.comp_apply, ← rk_prod_tens]; refine rk_mono (tens_mono ?_ le_rfl)
  let M := sub Y ⊓ (ball 1 : K.Mod κ).prod (ball 0 : K.Mod ν)
  have bdd : M ≤ ball 0 := inf_le_right.trans (by rw [← ball_prod]; gcongr; norm_num)
  have zero : (fib M).map .fst = ⊥ := by rw [← fib_map _ bdd]; exact fib_eq_bot (map_le_iff.2 (inf_le_right.trans inf_le_left)) one_pos
  have le : lead t N ≤ (fib M).map .snd := by
    rw [← fib_map _ bdd, lead, ← fib_inf_ball]
    refine fib.mono fun w ⟨m, n⟩ => ?_
    obtain ⟨u, p, e⟩ := Lin.Map.mem_image.1 (mem_twist_iff.1 m)
    refine ⟨Sum.elim (sub.onMap a u) w, mem_inf.2 ⟨?_, mem_prod.2 ⟨Lin.Map.mem_preimage.1 p, n⟩⟩, by simp⟩
    simpa [Y] using ⟨u, by simp [e, sub_scalarMap_apply]⟩
  intro v m
  obtain ⟨p, q⟩ := mem_prod.1 m
  obtain ⟨w, n, e⟩ := le q
  have z := mem_bot.1 (zero.le ⟨w, n, rfl⟩)
  convert add_mem (mem_comap.1 (red.comap_le Y .inl (e₁ ▸ p))) (fib_le_red inf_le_left n) using 1
  simp [funext_iff] at e z ⊢; simp [e, z]

def IsTight (X : K.Sub (ι ⊕ κ)) (Z : K.Sub μ) : Prop :=
  rk ((red X).tens (red Z)) = rk X * rk Z ∧ rk ((X.comap .inl).tens Z) = rk (X.comap .inl) * rk Z ∧ rk (X.tens Z) = rk X * rk Z

theorem graph_comap_inl {L : Lin} (a : L.Map ι κ) : a.graph.comap .inl = a.ker := by ext; simp [Lin.Map.mem_graph, Pi.zero_def]

theorem rk_tens_of_tight {P : OpRing K} {Z : K.Sub μ} (s : ∀ (ι : Type) [Finite ι] (t), P.Mem (scalarMap t : K.Map ι ι))
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ}, P.Mem a → IsTight a.graph Z) {X : K.Sub ι} (x : P.expr X) :
    rk ((red X).tens (red Z)) = rk X * rk Z ∧ rk (X.tens Z) = rk X * rk Z := by
  have value {ι : Type} [Finite ι] (X : K.Sub ι) : rk (X.tens Z) ≤ rk ((red X).tens (red Z)) := by simpa [tens] using red.le_rk_inf (X.left μ) (Z.right ι)
  have low {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {a : K.Map ι κ} {b : K.Map ι ν} (p : P.Mem a) (q : P.Mem b) :
      rk (a.image b.ker) * rk Z ≤ rk ((a.image b.ker).tens Z) := by
    have r₁ := (h q).2.1; have r₂ := (h (P.pair q p)).2.1
    rw [graph_comap_inl] at r₁ r₂
    rw [show (b.pair a).ker = b.ker ⊓ a.ker by ext; simp [funext_iff]] at r₂
    have e := (a.left μ).rk_exact (b.ker.tens Z)
    rw [tens_inf_left_ker] at e
    have l : (a.left μ).image (b.ker.tens Z) ≤ (a.image b.ker).tens Z := le_inf (((a.left μ).image_mono inf_le_left).trans (by simp))
      (Lin.Map.image_le_iff.2 (inf_le_right.trans (preserves_iff_le.1 (preserves_iff_rk.2 (h p).2.2.ge))))
    linear_combination rk_mono l - e - r₁ + r₂ + rk Z * a.rk_exact b.ker
  have range {ι κ : Type} [Finite ι] [Finite κ] {b : K.Map ι κ} (q : P.Mem b) : rk ((red b.range).tens (red Z)) ≤ rk b.range * rk Z := by
    have e (b : K.Map ι κ) : (Lin.Map.pair 1 b).range = b.graph := by
      ext v; simp only [Lin.Map.mem_image, Lin.Map.mem_graph]
      exact ⟨by rintro ⟨x, -, rfl⟩; simp, fun e => ⟨fun i => v (.inl i), by simp, by ext (_ | _) <;> simp [e]⟩⟩
    linarith [degenerate 1 b (red Z) fun t => e _ ▸ (h (P.comp (s _ t) q)).1.le, (low P.one q).trans (value _)]
  obtain ⟨α, β, _, _, a, b, p, q, rfl⟩ := x
  have k := degenerate a b (red Z) fun t => range (P.pair p (P.comp (s _ t) q))
  have l := (low q (P.zero (κ := α))).trans (value _)
  rw [show (0 : K.Map α α).ker = ⊤ by ext; simp] at l
  constructor <;> linarith [low p q, value (a.image b.ker)]

theorem isPacking_pHom {L L' : Lin} {P : Class L} {Φ : L.Sub (ι ⊕ Unit)} (φ : PHom P L') (m : P Φ) (p : IsPacking Φ) : IsPacking (φ Φ) where
  source := ⟨φ (packBase Φ), by rw [← φ.map_map _ m, p.packs.map_fst, φ.map_pow (P.packBase m)]⟩
  target := by rw [← φ.map_map _ m, p.target, φ.map_top]
  functional := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.functional)
  injective := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.injective)

theorem red_pack {Φ : K.Sub (ι ⊕ Unit)} {Z : K.Sub ι} (p : IsPacking Φ) (q : IsPacking (red Φ)) (i : Indep Z Φ) : red (pack Φ Z) = pack (red Φ) (red Z) := by
  have j : Indep (red Z) (red Φ) := red.indep i
  have r {L : Lin} [Tensor L] {Φ : L.Sub (ι ⊕ Unit)} {Z : L.Sub ι} (p : IsPacking Φ) (i : Indep Z Φ) : rk (Φ ⊓ Z.comap .fst) = rk Z / Nat.card ι := by
    rw [← p.rk_pack i, pack, rk_map_eq fun v m z => ?_]
    have := (p.packs.zero_iff (x := v ∘ .inl) (y := v ∘ .inr) (by simpa using m.1)).2 (by simpa using! z)
    exact funext (Sum.rec (congrFun this) (by simpa [funext_iff] using z))
  refine red.eq_of_ge (le_trans ?_ (red.map_le ..)) (by rw [p.rk_pack i, q.rk_pack j, red.rk_eq])
  rw [red.map_inf_of_rk (by rw [red.map_comap_fst, r p i, r q j, red.rk_eq]), red.map_comap_fst, pack]

variable (K) in
def tame : OpRing K where
  Mem a := poleLen a.graph ≠ ∞
  ofMat := by simp
  comp h k := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (poleLen_comp ..)
  pair h k := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, k⟩) (poleLen_pair ..)

namespace Space
variable (x : Space K R)

def ring : OpRing x.Ω := x.hom.range.inter (tame _)

theorem hasCopies : x.ring.HasCopies R := fun f ⟨⟨_, r⟩, p⟩ => ⟨⟨_, x.map_perm f r⟩, (poleLen_onMap_perm ..).trans_ne p⟩

theorem expr_perm {X : x.Ω.Sub ι} {g : Perm Site} (f : ∀ s ∈ R, g s = s) : x.ring.expr X → x.ring.expr (perm g X) :=
  fun ⟨_, _, _, _, _, _, p, q, e⟩ => ⟨_, _, _, _, _, _, x.hasCopies f p, x.hasCopies f q, by simp [← e]⟩

variable {x}

theorem Extreme.isTight (h : x.Extreme) (inf : R.Infinite) (c : R.Countable) {a : x.Ω.Map ι κ} {Z : x.Ω.Sub μ} (m : x.ring.Mem a) (z : x.ring.expr Z)
    (i : IndepOver R a.graph Z) : IsTight a.graph Z := by
  obtain rfl | hb := eq_or_ne Z ⊥; · simp [IsTight]
  obtain rfl | ht := eq_or_ne Z ⊤; · simp [IsTight, mul_comm]
  have : Nonempty μ := not_isEmpty_iff.1 fun _ => hb (bot_unique fun _ _ => Subsingleton.elim ..)
  have n : (Nat.card μ : ℝ) ≠ 0 := by simpa using Nat.card_pos.ne'
  obtain ⟨S, s, oZ, inv⟩ : ∃ S : Set Site, S.Countable ∧ On S Z ∧ ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'},
      x.hom.Rel a a' → On (R ∪ Sᶜ) a.graph → Preserves a' Z := by
    obtain ⟨S, s, o⟩ := exists_on Z
    obtain ⟨_, _, _, _, u', v', ⟨⟨u, p⟩, -⟩, ⟨⟨v, q⟩, -⟩, rfl⟩ := z
    obtain ⟨T, t, ou, ov⟩ := Site.exists_large ((eventually_on u.graph).and (eventually_on v.graph))
    refine ⟨S ∪ T, s.union t, On.inl o, fun r o => Class.HasMap.image ?_ (Class.HasMap.preimage ?_ (Class.bot _))⟩
    · exact preserves_of_rel r p (preserves_iff_rk.2 ((x.commutes ⟨_, r⟩ ⟨_, p⟩).le (On.indepOver o ou (by grind))))
    · exact preserves_of_rel r q (preserves_iff_rk.2 ((x.commutes ⟨_, r⟩ ⟨_, q⟩).le (On.indepOver o ov (by grind))))
  obtain ⟨Φ, T, t, d, oΦ, p, q⟩ : ∃ (Φ : x.Ω.Sub (μ ⊕ Unit)) (T : Set Site), T.Countable ∧ Disjoint (R ∪ S) T ∧ On T Φ ∧ IsPacking Φ ∧ IsPacking (red Φ) := by
    obtain ⟨Φ, p, k⟩ := (const_isRich (K := x.Ω)).packings μ
    obtain ⟨T, t, o⟩ := exists_on Φ
    obtain ⟨g, d⟩ := Site.exists_disjoint t (c.union s)
    exact ⟨_, _, t.image g, d, On.image o g, p.perm g, isPacking_pHom (hasConstants x.Ω).emb.toPHom (SubField.perm_mem _ g k) (p.perm g)⟩
  have j := On.indep oZ oΦ (by grind)
  obtain ⟨⟨a₀, r⟩, fin⟩ := m
  obtain ⟨g, b, f, e, o, r₀, r₁, r₂⟩ := h.exists_copy (S := R ∪ S ∪ T) (E := pack Φ Z) inf (by grind) ((c.union s).union t)
    (Class.pack _ (On.inr oΦ) (On.inl (On.inr oZ)))
    (fun e => hb (eq_of_le_of_rk_le bot_le (by have := p.rk_pack j; simp [e, eq_div_iff n] at this; simp [this])).symm)
    (fun e => ht (eq_of_le_of_rk_le le_top (by have := p.rk_pack j; simp [e, eq_div_iff n] at this; simp [this])))
    (fun r o => Class.pack _ (preserves_of_indep (On.indep (x.on_hom c r o) oΦ (by grind))) (inv r (On.mono o (by grind)))) r fin
  refine of_copy c IsTight (fun g X Y => ?_) i f (e ▸ On.indepOver o oZ (by grind)) ?_
  · simp only [IsTight, red.map_perm, ← Hom.map_comap, ← perm_tens, Emb.rk_eq, imp_self]
  have k := On.indep o oΦ (by grind)
  have eq {L : Lin} [Tensor L] {ι : Type} [Finite ι] {Φ : L.Sub (μ ⊕ Unit)} {Z : L.Sub μ} {X : L.Sub ι} (p : IsPacking Φ) (j : Indep Z Φ) (k : Indep X Φ) :
      rk (X.tens Z) = rk (X ⊓ (pack Φ Z).pow ι) * Nat.card μ := by rw [← p.pack_tens k, p.rk_packAlong (by indep), div_mul_cancel₀ _ n]
  rw [e, IsTight, eq q (red.indep j) (red.indep k), eq p j k, eq p j (by indep), ← red_pack p q j, graph_comap_inl, rk_graph_inf_pow r₀, r₁, r₂,
    p.rk_pack j, b.rk_graph]
  simp only [mul_assoc, div_mul_cancel₀ _ n, and_self]

theorem Extreme.rk_tens (h : x.Extreme) (inf : R.Infinite) (c : R.Countable) {X : x.Ω.Sub ι} {Z : x.Ω.Sub μ} (m : x.ring.expr X) (z : x.ring.expr Z)
    (i : IndepOver R X Z) : rk ((red X).tens (red Z)) = rk X * rk Z ∧ rk (X.tens Z) = rk X * rk Z := by
  obtain ⟨_, _, _, _, a, b, p, q, e⟩ := m
  obtain ⟨g, f, i₁, i₂, i₃⟩ := exists_freshPerm c ((eventually_indepOver R Z X).and ((eventually_indepOver R Z a.graph).and (eventually_indepOver R Z b.graph)))
  refine of_copy c (fun X Z => rk ((red X).tens (red Z)) = rk X * rk Z ∧ rk (X.tens Z) = rk X * rk Z)
    (by simp only [red.map_perm, ← perm_tens, Emb.rk_eq, imp_self, implies_true]) i f i₁.symm ?_
  refine rk_tens_of_tight (P := x.ring.inter (.ofClass (ApartOver R Z))) (fun ι _ t => ⟨⟨⟨scalarMap t, ?_⟩, poleLen_scalarMap t⟩, .of_left (by simp)⟩)
    (fun m => h.isTight inf c m.1 z m.2) ⟨_, _, _, _, _, _, ⟨x.hasCopies f p, ?_⟩, ⟨x.hasCopies f q, ?_⟩, by simp [← e]⟩
  · simpa using x.off (a := (scalarMap t : K.Map ι ι)) (by simp) (poleLen_scalarMap t)
  · rw [Hom.map_graph] at i₂; exact i₂.symm
  · rw [Hom.map_graph] at i₃; exact i₃.symm

end Space
end RankTwoForms.Eigen
