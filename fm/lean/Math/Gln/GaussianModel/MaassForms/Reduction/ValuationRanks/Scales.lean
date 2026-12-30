import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Length
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.PairRanks

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Places (val)
noncomputable section

theorem exists_ratio {Γ : ℝ → ℝ → Prop} (add : ∀ {x y x' y'}, Γ x y → Γ x' y' → Γ (x + x') (y + y')) (pos : ∀ {x y}, Γ x y → 0 ≤ x → 0 < y)
    (a : ∃ x y, Γ x y ∧ 0 < x) (b : ∃ x y, Γ x y ∧ y < 0) : ∃ t > 0, ∀ x y, Γ x y → t * x ≤ y := by
  have mul {x y} (h : Γ x y) {n : ℕ} (p : 1 ≤ n) : Γ (n * x) (n * y) := by
    induction n, p using Nat.le_induction with
    | base => simpa
    | succ n _ ih => simpa [add_mul] using add ih h
  have key {x y u w} (h : Γ x y) (k : Γ u w) (n : x < 0) (p : 0 < u) : y / x ≤ w / u := le_of_not_gt fun l => by
    have w0 := pos k p.le
    rw [← neg_div_neg_eq y, div_lt_div_iff₀ p (neg_pos.2 n)] at l
    have y0 : 0 < -y := by nlinarith
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn ((div_lt_div_iff₀ y0 (neg_pos.2 n)).2 (mul_comm (-y) u ▸ l))
    have q0 : 0 < q := Rat.cast_pos.1 ((div_pos w0 y0).trans lo)
    lift q to ℚ≥0 using q0.le
    have d : (0 : ℝ) < q.den := by simp
    rw [Rat.cast_nnratCast, NNRat.cast_def] at lo hi
    linarith [(div_lt_div_iff₀ y0 d).1 lo, pos (add (mul h (NNRat.num_pos.2 (mod_cast q0 : 0 < q))) (mul k q.den_pos))
      (by linarith [(div_lt_div_iff₀ d (neg_pos.2 n)).1 hi])]
  obtain ⟨u, w, a⟩ := a; obtain ⟨x, y, b, n⟩ := b
  obtain ⟨t, lo, hi⟩ := exists_between_of_forall_le (s := {t | ∃ x y, Γ x y ∧ x < 0 ∧ y / x = t}) (t := {t | ∃ x y, Γ x y ∧ 0 < x ∧ y / x = t})
    ⟨_, x, y, b, lt_of_not_ge fun p => (pos b p).not_gt n, rfl⟩ ⟨_, u, w, a.1, a.2, rfl⟩ (by rintro _ ⟨_, _, h, n, rfl⟩ _ ⟨_, _, k, p, rfl⟩; exact key h k n p)
  have m : x < 0 := lt_of_not_ge fun p => (pos b p).not_gt n
  refine ⟨t, (div_pos_of_neg_of_neg n m).trans_le (lo ⟨x, y, b, m, rfl⟩), fun x y h => ?_⟩
  obtain n | rfl | p := lt_trichotomy x 0
  exacts [(div_le_iff_of_neg n).1 (lo ⟨x, y, h, n, rfl⟩), by simpa using (pos h le_rfl).le, (le_div_iff₀ p).1 (hi ⟨x, y, h, p, rfl⟩)]

def IsEnd (l : Filter ℝ) : Prop := l = 𝓝[>] 0 ∨ l = atTop

namespace IsEnd
variable {l : Filter ℝ} (h : IsEnd l)
include h
theorem neBot : l.NeBot := by obtain rfl | rfl := h <;> infer_instance
theorem pos : ∀ᶠ s in l, 0 < s := by obtain rfl | rfl := h; exacts [self_mem_nhdsWithin, eventually_gt_atTop 0]

theorem mul {c : ℝ} (p : 0 < c) : Tendsto (c * ·) l l := by
  obtain rfl | rfl := h
  exacts [by simpa using Filter.TendstoNhdsWithinIoi.const_mul p (tendsto_id (x := 𝓝[>] 0)), tendsto_id.const_mul_atTop p]
end IsEnd

def Scales (t : ℝ) (f g : ℝ → ℝ) : Prop := ∀ ⦃s s'⦄, s < s' → f s ≤ g (t * s') ∧ g (t * s) ≤ f s'

def ScalesPos (t : ℝ) (f g : ℝ → ℝ) : Prop := ∀ ⦃s s'⦄, 0 < s → s < s' → f s ≤ g (t * s') ∧ g (t * s) ≤ f s'

theorem ScalesPos.tendsto {t f g l c} (h : ScalesPos t f g) (p : 0 < t) (e : IsEnd l) (k : Tendsto g l (𝓝 c)) : Tendsto f l (𝓝 c) :=
  ((k.comp (e.mul p)).comp (e.mul one_half_pos)).squeeze' ((k.comp (e.mul p)).comp (e.mul two_pos))
    (e.pos.mono fun _ p => (h (by positivity) (by linarith)).2) (e.pos.mono fun _ p => (h p (by linarith)).1)

variable {L : Lin} [World L] [Sheaves L] [Places L] {v v' : L.Place} (ϖ : Powers v) (ϖ' : Powers v') {ι κ : Type} [Finite ι] [Finite κ] {s t : ℝ}
  {E : SubField L} {a : L.Map ι κ}

variable (v v') in
def SameValues (σ : PartialFieldEmb E L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, E X → E Y → exc (val v' (σ X)) (val v' (σ Y)) = exc (val v X) (val v Y)

theorem SameValues.rk_map {σ : PartialFieldEmb E L} (h : SameValues v v' σ) (f : Mat ι κ) {X} (m : E X) : rk ((val v' (σ X)).map f) = rk ((val v X).map f) := by
  have := h m (E.comap (f := f) E.bot)
  simp only [σ.map_comap f E.bot, σ.map_bot, Places.val_comap _ f Neutral.bot, Lax.map_bot, excess_eq_rank_sub_rank_inf₂] at this
  linarith [rk_exact f (val v X), rk_exact f (val v' (σ X))]

theorem SameValues.pol_eq {σ : PartialFieldEmb E L} (h : SameValues v v' σ) (m : E.HasMap a) : pol (val v') (σ.onMap a) = pol (val v) a := by
  rw [Valuations.pol_eq, Valuations.pol_eq, σ.graph_onMap m, h.rk_map _ m]

namespace Powers

def HasScale (E : SubField L) : Prop := ∀ ⦃s t⦄, s < t → ∃ τ ∈ autOver E.toClass, ϖ.LiesIn τ s t

def Multiplies (σ : PartialFieldEmb E L) (t : ℝ) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃a : L.Map ι κ⦄, E.HasMap a → Scales t (ϖ.r · a) (ϖ'.r · (σ.onMap a))

variable [HasCopies L]

theorem exists_liesIn (const : constants L ≤ E) (m : E.HasMap a) (l : ϖ.r s a < ϖ.r t a) : ∃ τ ∈ autOver E.toClass, ϖ.LiesIn τ s t := by
  obtain ⟨c, mc, k⟩ := ϖ.exists_smith (.of_le const) m s
  obtain ⟨n, p⟩ := exists_lt_nsmul (a := ϖ.r t (a.comp (1 - c.comp a))) (by linarith [k.r_high t, ϖ.r_mono a (min_le_right t s)]) 1
  obtain ⟨b, mb, lo, hi⟩ : ∃ b : L.Map (Fin n × ι) (Fin n × κ), E.HasMap b ∧ ϖ.r s b ≤ 0 ∧ 1 ≤ ϖ.r t b :=
    ⟨_, (m.comp (.sub .one (mc.comp m))).right, by grw [r_right, k.rest]; simp, by simpa [r_right] using p.le⟩
  obtain ⟨c, mc, k⟩ := ϖ.exists_smith (.of_le const) mb t
  obtain ⟨A, mA, -, le, one⟩ := (Integers.rich const).exists_between (t := 1) E.bot ((mc.comp mb).image E.top) bot_le (by simp) (hi.trans k.rk_source.ge)
  have fix (u) (h : u ∈ A) : c (b u) = u := by obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 (le h); exact k.inv _
  obtain ⟨i, q, mi, nq, pi, -, e⟩ := exists_lattice v (κ := Unit) const mA .one (by simpa)
  obtain ⟨i', q', -, nq', pi', -, e'⟩ := exists_lattice v (κ := Unit) const (mb.image mA) .one (by
    simpa [one, show A ⊓ b.ker = ⊥ from le_bot_iff.1 fun u m => by rw [← fix u m.1, mem_bot.1 (Lin.Map.mem_preimage.1 m.2)]; simp] using b.rk_exact A)
  refine ⟨⟨q'.comp (b.comp i), q.comp (c.comp i'), Lin.Map.ext fun u => ?_, Lin.Map.ext fun u => ?_⟩, (nq'.mono const).comp (mb.comp mi),
    (ϖ.r_comp_left _ (pol_neutral nq').le).trans ((ϖ.r_comp_right _ pi).trans lo), (ϖ.r_comp_left _ (pol_neutral nq).le).trans ((ϖ.r_comp_right _ pi').trans k.r_inv)⟩
  · obtain ⟨m, z⟩ := (e' u _).1 rfl; obtain ⟨x, m, y⟩ := Lin.Map.mem_image.1 m
    simpa [← y, fix x m, (e (q x) x).2 ⟨m, rfl⟩] using z
  · obtain ⟨m, z⟩ := (e u _).1 rfl
    simpa [fix _ m, (e' (q' (b (i u))) _).2 ⟨Lin.Map.mem_image.2 ⟨_, m, rfl⟩, rfl⟩] using z

theorem hasScale_of_small (const : constants L ≤ E) (h : ∀ δ > 0, ∃ a : L.Map ι κ, E.HasMap a ∧ ∃ s > 0, ϖ.r s a < ϖ.r δ a) : ϖ.HasScale E := by
  suffices k : ∀ x y, 0 ≤ x → x < y → ∃ τ ∈ autOver E.toClass, ϖ.LiesIn τ x y from fun x y l => by
    obtain n | p := le_or_gt y 0
    · obtain ⟨τ, m, k⟩ := k (-y) (-x) (by simpa) (by simpa); exact ⟨_, inv_mem m, by simpa using k.inv⟩
    · obtain ⟨τ, m, k⟩ := k (max x 0) y (by simp) (max_lt l p); exact ⟨_, m, k.mono (by simp) le_rfl⟩
  intro x y x0 l
  obtain ⟨a, m, s, p, k⟩ := h ((y - x) / 2) (by linarith)
  have low : s ∈ lowerBounds {u | ϖ.r s a < ϖ.r u a} := fun _ h => ((ϖ.monotone_r a).reflect_lt h).le
  obtain ⟨e, g⟩ := Real.exists_isGLB (s := {u | ϖ.r s a < ϖ.r u a}) ⟨(y - x) / 2, k⟩ ⟨s, low⟩
  have e0 := p.trans_le (g.2 low)
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, x < n * e ∧ n * e < y := ⟨⌊x / e⌋₊ + 1, (div_lt_iff₀ e0).1 (Nat.lt_succ_floor _), by
    push_cast; linarith [g.1 k, (le_div_iff₀ e0).1 (Nat.floor_le (div_nonneg x0 e0.le))]⟩
  have n0 : (0 : ℝ) < n := pos_of_mul_pos_left (x0.trans_lt lo) e0.le
  obtain ⟨u, k, -, hi⟩ := g.exists_between ((lt_div_iff₀' n0).2 hi)
  obtain ⟨τ, m, k⟩ := ϖ.exists_liesIn const m (s := x / n) ((le_of_not_gt fun h => (g.1 h).not_gt ((div_lt_iff₀' n0).2 lo)).trans_lt (k.out.trans_le (ϖ.r_mono a hi.le)))
  exact ⟨_, pow_mem m n, by simpa [mul_div_cancel₀ _ n0.ne'] using k.pow n⟩

variable {ϖ ϖ'} {σ : PartialFieldEmb E L}

theorem HasScale.exists_multiplies (scale : ϖ.HasScale E) (same : SameValues v v' σ) {τ} (m : τ ∈ autOver E.toClass) (h : ϖ.LiesIn τ s t) (p : 0 < s)
    (pos : ∃ w > 0, ϖ'.r w (σ.onMap τ.1) < 1) (fin : ∃ w, 0 < ϖ'.r w (σ.onMap τ.1)) : ∃ t > 0, ϖ.Multiplies ϖ' σ t := by
  have inv {τ} (m : τ ∈ autOver E.toClass) : σ.onMap τ.1 * σ.onMap τ⁻¹.1 = 1 := by
    rw [Lin.Map.mul_eq_comp, ← σ.onMap_comp m (inv_mem m), ← Lin.Map.mul_eq_comp]; simp
  obtain ⟨t, t0, k⟩ := exists_ratio (Γ := fun x y => ∃ a : L.Map Unit Unit, E.HasMap a ∧ ϖ.r x a ≤ 0 ∧ 0 < ϖ'.r y (σ.onMap a)) (by
      rintro x y x' y' ⟨a, m, h, k⟩ ⟨b, n, h', k'⟩
      obtain ⟨g, i⟩ := exists_indep (σ.onMap b).graph (σ.onMap a).graph
      have m' : E.HasMap ((perm g).onMap a) := by rw [Class.HasMap, ← Hom.map_graph]; exact E.perm_mem g m
      have : σ.onMap ((perm g).onMap a) = (perm g).onMap (σ.onMap a) := Lin.Map.graph_injective (by
        rw [σ.graph_onMap m', ← Hom.map_graph, ← Hom.map_graph, σ.graph_onMap m]; exact σ.map_perm g m)
      refine ⟨_, m'.comp n, (ϖ.r_comp ..).trans (add_nonpos (by simpa) h'), (mul_pos k' k).trans_le ?_⟩
      rw [Hom.map_graph] at i; simpa [m', n, this] using ϖ'.le_r_tens i y' y)
    (fun ⟨a, m, h, k⟩ p => lt_of_not_ge fun n => k.ne' (ϖ'.r_of_nonpos (by grw [same.pol_eq m, ← ϖ.r_at_zero, ϖ.r_mono a p, h]) n))
    (fin.elim fun w k => ⟨s, w, ⟨_, m, h.1, k⟩, p⟩) (pos.elim fun w k => ⟨-t, -(w / 2), ⟨_, inv_mem m, h.2, by
      have := ϖ'.r_comp w (-(w / 2)) (σ.onMap τ⁻¹.1) (σ.onMap τ.1)
      rw [← Lin.Map.mul_eq_comp, inv m, ϖ'.r_one (by linarith)] at this; simp at this; linarith⟩, by linarith⟩)
  refine ⟨t, t0, fun ι κ _ _ a ma s s' l => ?_⟩
  obtain ⟨x, lo, l⟩ := exists_between l; obtain ⟨y, l, hi⟩ := exists_between l
  obtain ⟨τ, m, h⟩ := scale l
  have bounds {v} (ϖ : Powers (L := L) v) {τ τ' : L.Map Unit Unit} (a : L.Map ι κ) {x y} (e : τ * τ' = 1) (h : ϖ.r x τ ≤ 0) (h' : ϖ.r (-y) τ' ≤ 0) :
      ϖ.r x a ≤ pol (val v) ((diag κ τ').comp a) ∧ pol (val v) ((diag κ τ').comp a) ≤ ϖ.r y a :=
    ⟨by simpa [← Lin.Map.comp_assoc, ← Lin.Map.mul_eq_comp, ← map_mul, e, ϖ.r_diag h, r_at_zero] using ϖ.r_comp x 0 ((diag κ τ').comp a) (diag κ τ),
      by simpa [ϖ.r_diag h', r_at_zero] using ϖ.r_comp (-y) y a (diag κ τ')⟩
  have A := bounds ϖ a τ.mul_inv (h.mono lo.le hi.le).1 (h.mono lo.le hi.le).2
  have B := bounds ϖ' (σ.onMap a) (x := t * s) (y := t * s') (inv m) (le_of_not_gt fun p => by nlinarith [k _ _ ⟨_, m, h.1, p⟩])
    (le_of_not_gt fun p => by nlinarith [k _ _ ⟨_, inv_mem m, h.2, p⟩])
  rw [← pOnMap_diag _ (inv_mem m), ← σ.onMap_comp (hasMap_diag (inv_mem m)) ma, same.pol_eq ((hasMap_diag (inv_mem m)).comp ma)] at B
  exact ⟨A.1.trans B.2, B.1.trans A.2⟩

theorem Multiplies.rOn (h : ϖ.Multiplies ϖ' σ t) (const : constants L ≤ E) (same : SameValues v v' σ) (f : Mat ι κ) {A} (m : E A) :
    ScalesPos t (ϖ.rOn · A (.ofMat f)) (ϖ'.rOn · (σ A) (.ofMat f)) := fun _ _ _ l => by
  obtain ⟨e, n, k⟩ := exists_proj v (.of_le const) m
  have im : σ A = (σ.onMap e).range := by rw [← k.range, σ.map_image n E.top, σ.map_top]
  have idem : (σ.onMap e).comp (σ.onMap e) = σ.onMap e := by rw [← σ.onMap_comp n n]; congr 1; ext1; exact k.fix (k.mem _)
  have k' : IsProj v' (σ A) (σ.onMap e) := ⟨(same.pol_eq n).trans_le k.pol, by simp [im], fun m => by
    obtain ⟨u, -, rfl⟩ := Lin.Map.mem_image.1 (im ▸ m); exact congr($idem u)⟩
  simpa [ϖ.rOn_eq _ _ k, ϖ'.rOn_eq _ _ k', n] using h (.comp (.ofMat f) n) l

end Powers
end
end Maass.Reduction.ValuationRanks.Valuations
