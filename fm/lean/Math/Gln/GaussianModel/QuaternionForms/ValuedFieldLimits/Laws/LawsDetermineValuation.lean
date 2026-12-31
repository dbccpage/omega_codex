import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.Rings.Main
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E F : Type} [VField E] [VField F] {φ : E →ₒ F} {a b c d i w : E}

namespace SameLaws

variable (φ) in
def mild : Subring E where
  carrier := {a | pole a ≠ ∞ ∧ pole (φ a) ≠ ∞}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := ⟨ne_top_of_le_ne_top (by simp [h.1, k.1]) (pole_add_le ..),
    map_add φ _ _ ▸ ne_top_of_le_ne_top (by simp [h.2, k.2]) (pole_add_le ..)⟩
  mul_mem' h k := ⟨ne_top_of_le_ne_top (by simp [h.1, k.1]) (pole_mul_le ..),
    map_mul φ _ _ ▸ ne_top_of_le_ne_top (by simp [h.2, k.2]) (pole_mul_le ..)⟩

variable (φ) in
structure PreservesLengthAt (a : E) : Prop where
  mild : a ∈ mild φ
  ell : ell (φ a) = ell a

theorem PreservesLengthAt.mul (h : PreservesLengthAt φ a) (k : PreservesLengthAt φ b) : PreservesLengthAt φ (a * b) :=
  ⟨mul_mem h.1 k.1, by rw [map_mul, ell_mul h.1.1 k.1.1, ell_mul h.1.2 k.1.2, h.2, k.2]⟩

theorem ell_of_inverse (e : a * b = 1) (h : pole a ≠ ∞) (k : pole b ≠ ∞) : ∃ r : ℝ, ell a = r ∧ ell b = (-r : ℝ) := by
  have p : HasMean a := ⟨len_eq_pole e ▸ k, h⟩
  have q : HasMean b := ⟨len_eq_pole (mul_eq_one_symm e) ▸ h, k⟩
  have := mean_mul p q
  exact ⟨_, p.ell_eq, by rw [q.ell_eq]; congr 1; simp [e] at this; linarith⟩

theorem PreservesLengthAt.inverse (h : PreservesLengthAt φ a) (e : a * b = 1) (k : b ∈ SameLaws.mild φ) : PreservesLengthAt φ b := by
  obtain ⟨r, p, q⟩ := ell_of_inverse e h.1.1 k.1
  obtain ⟨s, p', q'⟩ := ell_of_inverse (by rw [← map_mul, e, map_one]) h.1.2 k.2
  exact ⟨k, by have := h.2; simp_all⟩

theorem PreservesLengthAt.involution (e : a * a = 1) (k : a ∈ SameLaws.mild φ) : PreservesLengthAt φ a := by
  obtain ⟨r, p, q⟩ := ell_of_inverse e k.1 k.1
  obtain ⟨s, p', q'⟩ := ell_of_inverse (by rw [← map_mul, e, map_one]) k.2 k.2
  refine ⟨k, ?_⟩
  simp only [p, p', EReal.coe_eq_coe_iff] at q q' ⊢
  linarith

theorem PreservesLengthAt.mild_inverse (h : PreservesLengthAt φ a) (e : a * b = 1) (l : len a ≠ ∞) : b ∈ SameLaws.mild φ := by
  refine ⟨len_eq_pole e ▸ l, len_eq_pole (a := φ a) (b := φ b) (by rw [← map_mul, e, map_one]) ▸ fun t => ?_⟩
  have := h.2.trans (HasMean.ell_eq ⟨l, h.1.1⟩)
  rw [QuaternionForms.ell, t, EReal.coe_ennreal_top, EReal.top_sub (by simpa using h.1.2)] at this
  simp at this

variable (φ) in
def PreservesLengthOn (M : Submodule (consts E) E) : Prop := ∀ a ∈ M, PreservesLengthAt φ a

variable {M : Submodule (consts E) E}

theorem PreservesLengthOn.schur (h : PreservesLengthOn φ M) (o : 1 ∈ M) (hw : w ∈ M) (hb : b ∈ M) (hd : d ∈ M) (hc : c ∈ M) (e : d * i = 1) (l : len d ≠ ∞) :
    PreservesLengthAt φ (w + b * i * c) := by
  obtain ⟨u, um, uu, u1, ap⟩ : ∃ u : Fin 2 → Fin 2 → E, (∀ i j, u i j ∈ consts E) ∧ (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧
      u 0 0 + u 1 1 = 1 ∧ u ⫫ (w, b, c, d, i) := by
    obtain ⟨u, p, q, -⟩ := exists_matrix_units (Const E) (Fin 2)
    obtain ⟨g, ap⟩ := exists_apart_copy (fun i j => (u i j : E)) (w, b, c, d, i)
    refine ⟨_, fun i j => CField.smul_const g (u i j).mem, fun i j k l => ?_, ?_, ap⟩
    · simp only [Pi.smul_apply, ← smul_mul', ← Const.coe_mul, p]; split <;> simp
    · simpa using congr(g • ($q : Const E).val)
  simp only [apart_prod] at ap
  obtain ⟨_, _, _, _, _⟩ := ap
  obtain ⟨m, me⟩ : ∃ m : E → E → E → E → E, ∀ a b c d, m a b c d = u 0 0 * a + u 0 1 * b + u 1 0 * c + u 1 1 * d := ⟨_, fun _ _ _ _ => rfl⟩
  have mul {a b c d} (a' b' c' d') (p : (a, b, c, d) ⫫ u) :
      m a b c d * m a' b' c' d' = m (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
    have k {a : E} (p : a ⫫ u) (i j k l b) : u i j * a * (u k l * b) = if j = k then u i l * (a * b) else 0 := by
      rw [((p.symm.apply k).apply l).symm.commute.mul_mul_mul_comm, uu]; simp
    simp only [prod_apart] at p
    simp [me, mul_add, add_mul, k p.1, k p.2.1, k p.2.2.1, k p.2.2.2]
    abel
  have diag (a) : m a 0 0 a = a := by simp [me, ← add_mul, u1]
  have mem {a b c d} (p : a ∈ M) (q : b ∈ M) (r : c ∈ M) (s : d ∈ M) : PreservesLengthAt φ (m a b c d) :=
    have k (i j) {a} (p : a ∈ M) : u i j * a ∈ M := M.smul_mem ⟨_, um i j⟩ p
    h _ (me .. ▸ add_mem (add_mem (add_mem (k _ _ p) (k _ _ q)) (k _ _ r)) (k _ _ s))
  have mi {a b c d} (p : a ∈ mild φ) (q : b ∈ mild φ) (r : c ∈ mild φ) (s : d ∈ mild φ) : m a b c d ∈ mild φ :=
    have k (i j) : u i j ∈ mild φ := mul_one (u i j) ▸ (h _ (M.smul_mem ⟨_, um i j⟩ o)).1
    me .. ▸ add_mem (add_mem (add_mem (mul_mem (k ..) p) (mul_mem (k ..) q)) (mul_mem (k ..) r)) (mul_mem (k ..) s)
  have im := (h d hd).mild_inverse e l
  have z := M.zero_mem
  have L : PreservesLengthAt φ (m 1 0 (-(b * i)) (-1)) := .involution (by rw [mul _ _ _ _ (by apart)]; simp [diag])
    (mi (one_mem _) (zero_mem _) (neg_mem (mul_mem (h b hb).1 im)) (neg_mem (one_mem _)))
  have U : PreservesLengthAt φ (m 1 (i * c) 0 (-1)) := .involution (by rw [mul _ _ _ _ (by apart)]; simp [diag])
    (mi (one_mem _) (mul_mem im (h c hc).1) (zero_mem _) (neg_mem (one_mem _)))
  have D : PreservesLengthAt φ (m i 0 0 1) := (mem hd z z o).inverse (by rw [mul _ _ _ _ (by apart)]; simp [diag, e])
    (mi im (zero_mem _) (zero_mem _) (one_mem _))
  have X : PreservesLengthAt φ (m 1 0 0 (w + b * i * c)) := by
    convert D.mul (L.mul ((mem hd hc (neg_mem hb) hw).mul U)) using 1
    rw [mul _ _ _ _ (by apart), mul _ _ _ _ (by apart), mul _ _ _ _ (by apart)]
    simp [← mul_assoc d, e, mul_assoc, mul_eq_one_symm e]
  have S := mem z o o z
  convert X.mul (S.mul (X.mul S)) using 1
  rw [mul _ _ _ _ (by apart), mul _ _ _ _ (by apart), mul _ _ _ _ (by apart)]
  simp [diag]

theorem fraction_mem (h : Maximal (PreservesLengthOn φ) M) (o : 1 ∈ M) (hb : b ∈ M) (hd : d ∈ M) (hc : c ∈ M) (e : d * i = 1) (l : len d ≠ ∞) :
    b * i * c ∈ M := by
  refine h.2 (y := M ⊔ consts E ∙ b * i * c) (fun x m => ?_) le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨w, hw, _, k, rfl⟩ := Submodule.mem_sup.1 m
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 k
  simpa [Subring.smul_def, mul_assoc] using h.1.schur o hw (M.smul_mem q hb) hd hc e l

theorem exists_inverse_closed_preservesLengthAt (R : CSubring E) (h : ∀ a ∈ R, PreservesLengthAt φ a) :
    ∃ G : CSubring E, R ≤ G ∧ (∀ a ∈ G, PreservesLengthAt φ a) ∧ ∀ d ∈ G, len d ≠ ∞ → Ring.inverse d ∈ G := by
  obtain ⟨M, l, m⟩ := zorn_le_nonempty₀ {M | PreservesLengthOn φ M} (fun C s ch M m => ⟨sSup C, fun a k =>
    let ⟨N, p, q⟩ := (Submodule.mem_sSup_of_directed ⟨M, m⟩ ch.directedOn).1 k; s p a q, fun _ => le_sSup⟩)
    ⟨R.toSubring.toAddSubgroup.toAddSubmonoid, fun c a m => R.toSubring.mul_mem (R.const_mem c.2) m⟩ h
  have o : 1 ∈ M := l (one_mem R)
  have mul {a b} (p : a ∈ M) (q : b ∈ M) : a * b ∈ M := by simpa using fraction_mem m o p o q (mul_one 1) (by simp)
  refine ⟨⟨{ M.toAddSubgroup with one_mem' := o, mul_mem' := mul }, fun c k => l (R.const_mem k), fun g a (k : a ∈ M) => ?_⟩, l, m.1,
    fun d k n => by simpa using fraction_mem m o o k o (Ring.mul_inverse_cancel _ (isUnit_of_len n)) n⟩
  obtain ⟨θ, u, -, e⟩ := CField.serves E g ∅ (fun _ => a) countable_empty (by simp)
  obtain ⟨η, i⟩ := u.exists_right_inv
  have := mul (mul (l (R.coe_const_mem θ)) k) (l (R.coe_const_mem η))
  rwa [show (θ : E) * a = g • a * θ from e 0, mul_assoc, ← Const.coe_mul, i, Const.coe_one, mul_one] at this

theorem exists_block (G : CSubring E) (m : a ∈ G) {s : ℝ} (p : 0 ≤ s) : ∃ d ∈ G, len d ≠ ∞ ∧ ‖a - d‖ ≤ 2 * (1 - rks s a) := by
  obtain ⟨e, i, r⟩ := exists_idempotent (Const E) (rks_nonneg s a) (rks_le_one s a)
  replace i : (e : E) * e = e := mod_cast i
  have n := v_const_nonneg e.mem
  obtain ⟨γ, g⟩ := (CField.serves E).exists_generic (A := {(e : E), a}) (by simp)
  obtain ⟨δ, k⟩ := (CField.serves E).exists_generic (A := {e * γ * a, (e : E)}) (by simp)
  have b : rks s (e * γ * a * δ * e + (1 - e)) = 1 := by
    have x : rks s (e * γ * a) = _ := g.ofConst.rks_idem_mul i n s
    have y : rks s (e * γ * a * δ * e) = _ := k.ofConst.rks_mul_idem i n s
    rw [rks_add_of_blocks n n (by simp [← mul_assoc, i]) (by simp [mul_sub, i]) (by simp [mul_assoc, i]) (by simp [sub_mul, i]), y, x,
      rks_const (sub_mem (one_mem _) e.mem) p, rank_one_sub i]
    simp [r]
  obtain ⟨γ', g⟩ := g.isUnit.exists_left_inv
  obtain ⟨δ', k⟩ := k.isUnit.exists_right_inv
  have wg := within_const γ'.mem (Const.isUnit_coe.2 (.of_mul_eq_one _ g))
  have wk := within_const δ'.mem (Const.isUnit_coe.2 (.of_mul_eq_one_right _ k))
  refine ⟨γ' * (e * γ * a * δ * e + (1 - e)) * δ', by apply_rules [mul_mem, add_mem, sub_mem, one_mem, G.coe_const_mem], ?_, ?_⟩
  · rw [len_eq_lenTo (s := s) (by simpa [wk.rks_mul_right, wg.rks_mul_left])]; simp
  · have : a - γ' * (e * γ * a * δ * e + (1 - e)) * δ' = γ' * (1 - e) * ((γ * a * δ - 1) * δ') + γ' * e * γ * a * δ * (1 - e) * δ' := by
      trans ((γ' * γ : Const E) : E) * a * (δ * δ' : Const E) - γ' * (e * γ * a * δ * e + (1 - e)) * δ'
      · simp [g, k]
      · push_cast; noncomm_ring
    rw [this, two_mul, ← r, ← Const.rank_coe, ← rank_one_sub i]
    exact norm_add_le_of_le (rank_mul_le_mid ..) (rank_mul_le_mid ..)

theorem dense (G : CSubring E) (t : ConstSubfield.adjoin (G : Set E) = ⊤) (h : ∀ d ∈ G, len d ≠ ∞ → Ring.inverse d ∈ G) : Dense (G : Set E) := by
  suffices ∀ f ∈ closure (G : Set E), Ring.inverse f ∈ closure (G : Set E) from fun a =>
    (ConstSubfield.adjoin_le (K := ⟨⟨G.toSubring.topologicalClosure, fun c m => subset_closure (G.const_mem m), fun g _ m =>
      map_mem_closure (continuous_const_smul g) m fun _ => G.smul_mem g⟩, isClosed_closure, this _⟩) (s := G)).2 subset_closure (t ▸ ConstSubfield.mem_top)
  intro f m
  by_cases u : IsUnit f
  swap; exact subset_closure (by simp [Ring.inverse_non_unit _ u])
  rw [Metric.mem_closure_iff] at m ⊢
  intro ε p
  obtain ⟨a, m, l⟩ := m (ε / 3) (by positivity)
  rw [dist_eq_norm] at l
  obtain ⟨s, r, p⟩ := (((tendsto_rks_atTop a).eventually_const_lt (u := 1 - ε / 3)
    (by linarith [norm_sub_norm_le f a, isUnit_iff_rank.1 u])).and (eventually_ge_atTop 0)).exists
  obtain ⟨d, m, n, k⟩ := exists_block G m p
  refine ⟨_, h d m n, ?_⟩
  rw [dist_eq_norm', Ring.inverse_sub_inverse (by simp [u, isUnit_of_len n])]
  exact (rank_mul_le_mid ..).trans_lt (by linarith [norm_sub_le_norm_sub_add_norm_sub f a d])

theorem row_one (h : IsRow 1 a d) : ell d = -pole a := by
  obtain ⟨u, i, -, l⟩ := h.of_one
  rw [ell, len_eq_pole (Ring.mul_inverse_cancel d u), ← len_eq_pole (Ring.inverse_mul_cancel d u), l, pole_eq_zero.2 i]
  simp

def overlap (a b : E) : ℝ≥0∞ := ∫⁻ r in Iio 0, .ofReal (rks r a * rks r b)

theorem pole_row (h : IsRow a b d) (p : a ⫫ b) : pole d + overlap a b = pole a + pole b := by
  unfold pole overlap
  rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun r => ?_
  rw [← ENNReal.ofReal_add (by simp) (by simp [mul_nonneg]), ← ENNReal.ofReal_add (by simp) (by simp)]
  congr 1; linarith [h.rks_eq p r]

theorem overlap_le (h : 0 ≤ v c) (a b : E) : overlap a b ≤ .ofReal ‖a - c‖ * pole b := by
  rw [pole, ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_mono (by fun_prop) fun r (l : r < 0) => ?_
  rw [ENNReal.ofReal_mul (by simp)]
  gcongr
  exact rks_le (lt_of_lt_of_le (mod_cast l) h) a

theorem le_overlap (r : ℝ) (a b : E) : .ofReal (rks r a * rks r b * -r) ≤ overlap a b := by
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Iio_self (a := r)))
  refine le_trans ?_ (setLIntegral_mono (f := fun _ => .ofReal (rks r a * rks r b)) (by fun_prop) fun s m => ?_)
  · rw [ENNReal.ofReal_mul (by simp [mul_nonneg])]; simp
  · have := m.1.le
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (rks_mono _ this) (rks_mono _ this) (by simp) (by simp))

def toInt {A : Type} [NRing A] (x : A →ᵣ F) (h : ∀ a, 0 ≤ v (x a)) : A →ᵣ 𝒪 F :=
  ⟨x.toRingHom.codRestrict (integers F) h, fun g a => 𝒪.ext (map_smul x g a)⟩

end SameLaws

open SameLaws in
theorem CSubring.v_map_of_laws (R : CSubring E) (φ : E →ₒ F) (t : ConstSubfield.adjoin (R : Set E) = ⊤) (p : ∀ a ∈ R, pole a ≠ ∞)
    (l : ∀ a ∈ R, ∀ s, rks s (φ a) = rks s a) (a : E) : v (φ a) = v a := by
  obtain ⟨G, le, fair, inv⟩ := exists_inverse_closed_preservesLengthAt (φ := φ) R fun a m => ⟨⟨p a m, by simpa only [pole, l a m] using p a m⟩, by simp only [ell, len, pole, l a m]⟩
  have den := dense G (top_unique (t ▸ ConstSubfield.adjoin_mono le)) inv
  have row {a b} (p : a ∈ G) (q : b ∈ G) : ∃ d ∈ G, IsRow a b d ∧ IsRow (φ a) (φ b) (φ d) := by
    obtain ⟨γ, g⟩ := (CField.serves E).exists_generic (A := {a, b}) (by simp)
    refine ⟨a + b * γ, add_mem p (mul_mem q (by simp)), g.ofConst.isRow, ?_⟩
    rw [map_add, map_mul]
    exact (g.transport (toInt (φ.comp (Const.incl E)).toNHom fun c => (v_const_nonneg c.mem).trans (v_le_v_of_rks fun s => (l c (by simp) s).le))
      φ.toNHom (c' := 𝒪.incl F) (fun _ => rfl) (A' := {φ a, φ b}) (by simp [image_pair])).isRow
  have po {a} (m : a ∈ G) : pole (φ a) = pole a := by
    obtain ⟨d, m, p, q⟩ := row (one_mem G) m
    simpa [row_one p, row_one (map_one φ ▸ q)] using (fair d m).2
  obtain ⟨b, m, (n : ¬0 ≤ v b)⟩ := den.exists_mem_open (isClosed_le_v 0).isOpen_compl <|
    (exists_within E (s := -2) (s' := -1) (by norm_num)).imp fun a w (h : 0 ≤ v a) => absurd (EReal.coe_nonneg.1 (h.trans w.v_le)) (by norm_num)
  have fin := (fair b m).1.1
  have int (c : 𝒪 E) : 0 ≤ v (φ c) := by
    obtain ⟨s, ns, ps⟩ : ∃ s < 0, rks s (φ b) ≠ 0 := by
      rw [← pole_eq_zero, ← po m, pole_eq_zero, ← EReal.coe_zero, le_v_iff_rks] at n; simpa using n
    refine le_v_iff_rks.2 fun r' nr => ((rks_mono _ (le_max_left r' s)).trans ?_).antisymm (by simp)
    replace ps := ((rks_nonneg ..).lt_of_ne' ps).trans_le (rks_mono _ (le_max_right r' s))
    replace nr := neg_pos.2 (max_lt nr ns)
    generalize max r' s = r at *
    have (f : E) : rks r (φ f) * rks r (φ b) * -r ≤ ‖f - c‖ * (pole b).toReal := by
      refine den.induction (fun f k => ?_) (isClosed_le (by fun_prop) (by fun_prop)) f
      obtain ⟨g, ap⟩ := exists_apart_copy b f
      have m' := G.smul_mem g m
      obtain ⟨d, j, p, q⟩ := row k m'
      have e := pole_row q (by apart)
      rw [po j, po k, po m', ← pole_row p ap.symm, ENNReal.add_right_inj (fair d j).1.1] at e
      have := (le_overlap r ..).trans (e.trans_le (overlap_le c.v_nonneg ..))
      rw [pole_smul, ENNReal.ofReal_le_iff_le_toReal (by finiteness)] at this
      simpa using this
    have := this c
    rw [sub_self, norm_zero, zero_mul, mul_assoc] at this
    exact nonpos_of_mul_nonpos_left this (by positivity)
  obtain ⟨ψ, e⟩ := (toInt (φ.toNHom.comp (𝒪.incl E)) int).exists_vHom <| by
    obtain ⟨d, -, p, q⟩ := row (one_mem G) m
    obtain ⟨u, i, -, p⟩ := p.of_one
    rw [map_one] at q
    obtain ⟨u', -, -, q⟩ := q.of_one
    have : len (φ (Ring.inverse d)) = _ * len (Ring.inverse d) := (toInt (φ.toNHom.comp (𝒪.incl E)) int).len_depth (a := .mk _ i) (.inr u.ringInverse)
    rw [len_eq_pole (b := φ d) (by rw [← map_mul, Ring.inverse_mul_cancel _ u, map_one]), ← len_eq_pole (Ring.inverse_mul_cancel _ u'), p, q, po m] at this
    exact (ENNReal.mul_eq_right (mt pole_eq_zero.1 n) fin).1 this.symm
  rw [← 𝒪.opHom_ext (φ := ψ.toOpHom) (ψ := φ) fun a => congr(($e a : F))]
  exact ψ.v_map a

end QuaternionForms
