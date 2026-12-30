import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.HeightPreservingCopies

noncomputable section
namespace QuaternionForms.Global.Export.Hidden
open GaussianFoundations Lin.Sub Sheaf Places Filter Topology MeasureTheory
open GaussianFoundations.Motives.GaloisCurveConstruction (Span)
variable {Λ Λ' : Lin} [World Λ] [World Λ'] {ι : Type} [Finite ι] {t : ℝ}

theorem height_sup_le_of_tail {I J : Λ.Sheaf Unit} (h : Sheaf.Apart J I) (l : ∀ v a, tail I v a ≤ t) (c : sheafCorank I ≤ t) :
    height (J ⊔ I) ≤ t * height J + sheafCorank J * height I := by
  have e : sheafCorank (J ⊔ I) = sheafCorank J * sheafCorank I := by simpa using sheafCorank_sup_pow h.symm
  have : ∫ v, locLen (J ⊔ I) v ≤ ∫ v, (t * locLen J v + sheafCorank J * locLen I v) := by
    refine integral_mono_ae (integrable_locLen _) (((integrable_locLen _).const_mul _).add ((integrable_locLen _).const_mul _)) ?_
    filter_upwards [ae_integrableOn_tail I, ae_integrableOn_tail J, ae_integrableOn_tail (J ⊔ I)] with v i j k
    simp only [locLen, ← integral_const_mul]
    rw [← integral_add (j.const_mul _) (i.const_mul _)]
    refine integral_mono k ((j.const_mul _).add (i.const_mul _)) fun a => ?_
    simp only [tail_sup h, e]; nlinarith [l v a, corank_le_tail J v a]
  rw [integral_add ((integrable_locLen _).const_mul _) ((integrable_locLen _).const_mul _)] at this
  simp only [integral_const_mul, integral_locLen, hiddenPart_sup h] at this
  nlinarith [hiddenDegree_nonneg J]

def Same (s : Span Λ' Λ) (I' : Λ'.Sheaf ι) (I : Λ.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : s.P.Sub κ) (f : Mat κ ι), Bdl X ∧ (sheaf (s.i X)).map f = I' ∧ (sheaf (s.j X)).map f = I

namespace Same
variable {s : Span Λ' Λ}

section
variable {I' J' : Λ'.Sheaf ι} {I J : Λ.Sheaf ι}

theorem of {X : s.P.Sub ι} (b : Bdl X) : Same s (sheaf (s.i X)) (sheaf (s.j X)) := ⟨ι, _, X, 1, b, by simp, by simp⟩

theorem map_prod_add {L : Lin} {κ μ : Type} [Finite κ] [Finite μ] (X : L.Sub κ) (Y : L.Sub μ) (f : Mat κ ι) (g : Mat μ ι) :
    (X.prod Y).map (f.comp .fst + g.comp .snd) = X.map f ⊔ Y.map g := by
  ext z; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup]
  constructor
  · rintro ⟨x, h, rfl⟩; exact ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, h, rfl⟩, _, ⟨y, k, rfl⟩, rfl⟩; exact ⟨Sum.elim x y, by simp [h, k], by simp⟩

theorem sup (h : Same s I' I) (k : Same s J' J) : Same s (I' ⊔ J') (I ⊔ J) := by
  obtain ⟨_, _, X, f, x, rfl, rfl⟩ := h; obtain ⟨_, _, Y, g, y, rfl, rfl⟩ := k
  refine ⟨_, _, X.prod Y, f.comp .fst + g.comp .snd, by in_class, ?_, ?_⟩ <;>
    rw [Lax.map_prod, sheaf_prod ((Ext.bdl_iff _).2 x) ((Ext.bdl_iff _).2 y), map_prod_add]

theorem copy (h : Same s I' I) (g) : Same s (move g I') (move g I) := by
  obtain ⟨_, _, X, f, x, rfl, rfl⟩ := h
  refine ⟨_, _, perm g X, f, by simpa, ?_, ?_⟩ <;> simp [Ext.map_perm, move_sheaf]

theorem eq (h : Same s I' I) : height I' = height I ∧ sheafCorank I' = sheafCorank I := by
  obtain ⟨_, _, X, f, x, rfl, rfl⟩ := h
  have k {L : Lin} [World L] (e : Ext s.P L) : height ((sheaf (e X)).map f) = ht X - ht (X ⊓ ker f) ∧
      sheafCorank ((sheaf (e X)).map f) = Nat.card ι - rk (X.map f) := by
    rw [height_map_sheaf _ (e.bdl_iff.2 x), ← e.ht_eq x, ← e.ht_eq (X := X ⊓ ker f) (by in_class), ← e.rk_eq]
    simp [sheafCorank, sat_sheaf (e.bdl_iff.2 x), -Emb.rk_eq]
  simp only [k, and_self]

end

theorem share_le {I' : Λ'.Sheaf Unit} {I} (h : Same s I' I) (c : sheafCorank I ≤ t) (l : ∀ v, share I' v ≤ t) (v) : share I v ≤ t := by
  have t0 := (sheafCorank_nonneg I).trans c
  have pow (n : ℕ) : ∃ (J' : Λ'.Sheaf Unit) (J : _), Same s J' J ∧ sheafCorank J ≤ t ^ (n + 1) ∧ height J ≤ (n + 1) * t ^ n * height I ∧
      ∀ v a, tail J v a = tail I v a ^ (n + 1) := by
    induction n with
    | zero => exact ⟨I', I, h, by simpa⟩
    | succ n i =>
      obtain ⟨J', J, k, d, b, e⟩ := i
      obtain ⟨S, m, i, i', j, j'⟩ := Site.exists_large ((eventually_lies I).and <| (eventually_lies I').and <| (eventually_lies J).and (eventually_lies J'))
      obtain ⟨g, -, o⟩ := GaussianFoundations.exists_copy Set.countable_empty m m (by simp)
      have p := Lies.apart j (Lies.image i g) o
      have q := k.sup (h.copy g)
      refine ⟨_, _, q, ?_, ?_, by simp [tail_sup p, e, pow_succ]⟩
      · rw [show sheafCorank (J ⊔ move g I) = sheafCorank J * sheafCorank I by simpa using sheafCorank_sup_pow p.symm, pow_succ]; gcongr; simp
      · grw [← q.eq.1, height_sup_le_of_tail (t := t) (Lies.apart j' (Lies.image i' g) o) (fun v a => by simpa using (tail_le_share ..).trans (l v))
          (by simpa [h.eq]), height_move, h.eq.1, k.eq.1, k.eq.2, b, d]
        · push_cast; apply le_of_eq; ring
        · simp
  refine le_of_forall_gt_imp_ge_of_dense fun u o => ?_
  have u0 := t0.trans_lt o
  have r0 : 0 ≤ t / u := by positivity
  have r1 := (div_lt_one u0).2 o
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1
  have lim := (((tendsto_self_mul_const_pow_of_lt_one r0 r1).add z).mul_const (height I)).div ((z.const_mul t).const_sub u) (by simpa using u0.ne')
  have : ∫ v, quantile I u v ≤ 0 := by
    refine (ge_of_tendsto' lim fun n => ?_).trans (by simp)
    obtain ⟨-, J, -, d, b, e⟩ := pow n
    have lt : t ^ (n + 1) < u ^ (n + 1) := by gcongr
    rw [show quantile I u = quantile J (u ^ (n + 1)) by ext; simp [quantile, e, pow_le_pow_iff_left₀, u0.le]]
    refine (integral_quantile_le (d.trans_lt lt)).trans ((div_le_div₀ ((height_nonneg J).trans b) (by linarith [hiddenDegree_nonneg J]) (sub_pos.2 lt) (by linarith)).trans_eq ?_)
    rw [Pi.div_apply, ← mul_div_mul_right (_ * _) (u - _) (pow_pos u0 n).ne', div_pow]
    congr 1 <;> field_simp
    ring
  have null := (integral_eq_zero_iff_of_nonneg (fun v => quantile_nonneg I u v) (integrable_quantile (c.trans_lt o))).1 (this.antisymm (integral_nonneg (by simp [Pi.le_def])))
  have : ∀ᵐ v, share I v ≤ u := by
    filter_upwards [null, ae_lt_quantile_iff I, ae_tail_zero I] with v a b e
    simpa [a, e] using b u (c.trans_lt o) 0 le_rfl
  exact (isClosed_le (continuous_share I) continuous_const).closure_subset (Measure.dense_of_ae this v)

end Same

theorem share_sup_eq {X Y : Λ.Sub ι} (x : Bdl X) (y : Bdl Y) (v) : share (sheaf X ⊔ sheaf Y) v = Nat.card ι - rk (val v X ⊔ val v Y) := by
  simp [share, x, y]

theorem rk_val_pack {Φ : Λ.Sub (ι ⊕ Unit)} {X Y : Λ.Sub ι} (p : IsPacking Φ) (n : Neutral Φ) (x : Indep X Φ) (y : Indep Y Φ) (v) :
    rk (val v (pack Φ X) ⊔ val v (pack Φ Y)) = rk (val v X ⊔ val v Y) / Nat.card ι := by
  have q : IsPacking (val v Φ) := by
    obtain ⟨⟨Q, a⟩, b, c, d⟩ := p
    have k {κ : Type} [Finite κ] {f : Mat _ κ} (h : Φ ⊓ ker f = ⊥) : val v Φ ⊓ ker f = ⊥ := by simpa [h, val_comap v f (Class.bot Neutral)] using (val_inf v n (X' := ker f) (by in_class)).symm
    exact ⟨⟨val v Q, by rw [← val_map _ _ n, a]; simp⟩, by rw [← val_map _ _ n, b]; simp, k c, k d⟩
  have e {X : Λ.Sub ι} (x : Indep X Φ) : val v (pack Φ X) = pack (val v Φ) (val v X) := by
    refine eq_of_le_of_rk_le ?_ (by simp [q.rk_pack (indep_val v x), p.rk_pack x])
    have l : val v (Φ ⊓ X.comap .fst) ≤ val v Φ := (val v).mono inf_le_left
    have : (val v (Φ ⊓ X.comap .fst)).map .snd = val v (pack Φ X) := by
      have r {L : Lin} [Ranked L] {Φ V : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (l : V ≤ Φ) : rk (V.map .snd) = rk V := rk_map_eq fun z m e => by
        have := (p.packs.zero_iff (x := z ∘ .inl) (y := z ∘ .inr) (by simpa using l m)).2 (by simpa [Function.comp_def] using e)
        ext (i | i)
        exacts [congrFun this i, by simpa using congrFun e i]
      exact eq_of_le_of_rk_le ((val v).map_le ..) (by simp [r q l, pack, r p inf_le_left])
    rw [← this]
    exact Lin.Sub.map_mono _ (le_inf l (((val v).mono inf_le_right).trans ((val v).comap_le ..)))
  rw [e x, e y, ← q.packs.pack_sup (indep_val v x).base (indep_val v y).base, q.rk_pack]
  exact (GaussianFoundations.Apart _).sup (indep_val v x) (indep_val v y)

theorem le_rk_val (s : Span Λ' Λ) {X' Y' : Λ'.Sub ι} {X Y} (a : s.Rel X' X) (b : s.Rel Y' Y) (x : Bdl X) (y : Bdl Y) (c : t ≤ rk (X ⊔ Y))
    (l : ∀ v, t ≤ rk (val v X' ⊔ val v Y')) (v) : t ≤ rk (val v X ⊔ val v Y) := by
  cases isEmpty_or_nonempty ι
  · exact (c.trans (rk_le_card _)).trans (by simp)
  obtain ⟨X, rfl, rfl⟩ := a; obtain ⟨Y, rfl, rfl⟩ := b
  rw [Ext.bdl_iff] at x y
  obtain ⟨S, m, ox, oy⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨Φ, p, b, z, o⟩ := exists_fresh_packing s.P ι m
  have x' : Bdl (pack Φ X) := Class.pack _ b x
  have y' : Bdl (pack Φ Y) := Class.pack _ b y
  have n : (0 : ℝ) < Nat.card ι := by simp [Nat.card_pos]
  have ix := On.indep_compl ox o; have iy := On.indep_compl oy o
  have k {L : Lin} [World L] (e : Ext s.P L) (v) :
      share (sheaf (e (pack Φ X)) ⊔ sheaf (e (pack Φ Y))) v = 1 - rk (val v (e X) ⊔ val v (e Y)) / Nat.card ι := by
    rw [share_sup_eq (e.bdl_iff.2 x') (e.bdl_iff.2 y'), Hom.map_pack, Hom.map_pack,
      rk_val_pack (p.hom e.toHom) ⟨e.bdl_iff.2 b, (e.ht_eq b).trans z⟩ (by simpa [Indep] using ix) (by simpa [Indep] using iy)]
    simp
  have := ((Same.of x').sup (.of y')).share_le (t := 1 - t / Nat.card ι) (by
    rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (s.j.bdl_iff.2 x'), sat_sheaf (s.j.bdl_iff.2 y'), ← Hom.map_sup, Emb.rk_eq,
      ← p.packs.pack_sup ix.base iy.base, p.rk_pack ((GaussianFoundations.Apart _).sup ix iy)]
    rw [← Hom.map_sup, Emb.rk_eq] at c; gcongr) (fun v => by grw [k, l v]) v
  rwa [k, sub_le_sub_iff_left, div_le_div_iff_of_pos_right n] at this

end QuaternionForms.Global.Export.Hidden
