import Gln.GaussianModel.SteinbergForms.Canonical.NearlyRational
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.GeneralSection
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ m : Type} [Finite ι] [Finite κ] [Finite m] {U : Set Site} {θ : ℝ}

theorem len_image (f : K.Map ι κ) (M Z) (w : f.act M ≲ Z := by within) : len (f.act M) Z = len M (f.submodulePreimage Z) := Filling.FilledFibreForms.len_act_eq f M Z w

theorem excess_range₂ (f : K.Map ι κ) (A) : exc f.range A = exc ⊤ (f.preimage A) := by
  have a := f.rk_exact (f.preimage A); have b := f.rk_exact ⊤
  rw [Lin.Map.image_preimage, inf_eq_right.2 (f.preimage_mono bot_le)] at a
  simp only [excess_eq_rank_sub_rank_inf₂, top_inf_eq] at b ⊢; linarith

theorem act_ball_le {f : K.Map ι κ} (h : f.act (ball 0) ≤ ball 0) (θ) : f.act (ball θ) ≤ ball θ := by simpa [← act_twist] using (twist θ).mono h

theorem act_pow_le (f : K.Map ι κ) (X : K.Sub Unit) (i : Indep f.graph X := by sites) : f.act (sub (X.pow ι)) ≤ sub (X.pow κ) := by
  rw [act_sub]; refine sub.mono fun z m => ?_
  obtain ⟨x, h, rfl⟩ := Lin.Map.mem_image.1 m
  obtain ⟨v, ⟨g, k⟩, rfl⟩ := (map_inf_pow i .fst).ge (mem_inf.2 ⟨by simp [-mem_map], h⟩)
  rw [Mat.pull_app, Lin.Map.mem_graph.1 g]; exact mem_pow.2 fun _ => mem_pow.1 k _

theorem onMap_left (f : K.Map ι κ) (x : ι × m → _) (k j) : sub.onMap (f.left m) x (k, j) = sub.onMap f (fun i => x (i, j)) k := by simp

theorem act_left (f : K.Map ι κ) (M : K.Mod ι) : (f.left m).act (M.left m) = (f.act M).left m := by
  ext z; simp only [mem_act, mem_left]
  refine ⟨fun ⟨x, h, e⟩ j => ⟨_, h j, by simp [← e]⟩, fun h => ?_⟩
  choose x h e using h
  exact ⟨fun p => x p.2 p.1, h, funext fun ⟨k, j⟩ => by rw [onMap_left]; exact congrFun (e j) k⟩

theorem act_product (f : K.Map ι κ) (M : K.Mod ι) (X : K.Mod m) (x : Lies U X) (o : On Uᶜ f.graph := by sites) (h : Lies Uᶜ M := by sites) :
    (f.left m).act (M ⊡ X) = f.act M ⊡ X := by
  have e : f.act M ⊡ X = ((M ⊡ X).comap (Mat.fst.left m) ⊓ sub f.graph ⊡ X).map (Mat.snd.left m) := by
    rw [show f.act M = (M.comap .fst ⊓ sub f.graph).map .snd by simp [Lin.Map.act, Lin.Map.image, relImage], map_product, inf_product, comap_product, inf_assoc, inf_eq_right.2]
    rw [sub_product, tens, Hom.map_inf]; exact inf_le_of_right_le (inf_le_of_right_le (by simp))
  have g {v} (k : v ∈ sub f.graph ⊡ X) : sub.onMap (f.left m) ((Mat.fst.left m).app v) = (Mat.snd.left m).app v := funext fun ⟨i, j⟩ => by
    have := mem_left.1 (product_le_left_span _ _ k) j
    rw [span_sub, Hom.map_graph, Lin.Map.mem_graph] at this; simpa using congrFun this i
  ext z; rw [e, mem_act]
  refine ⟨fun ⟨u, k, r⟩ => ?_, fun ⟨v, k, r⟩ => ⟨_, k.1, (g k.2).trans r⟩⟩
  obtain ⟨v, l, rfl⟩ := (map_product (Y := sub f.graph) (Z := X) .fst).le (product_mono_left (Y := M) (by simp) (by sites) (by sites) k)
  exact ⟨v, ⟨k, l⟩, (g l).symm.trans r⟩

theorem lies_preact {f : K.Map ι κ} {M} (o : On U f.graph := by sites) (h : Lies U M := by sites) : Lies U (f.submodulePreimage M) := by
  rw [show f.submodulePreimage M = (sub f.graph).relPreimage M by simp [Lin.Map.submodulePreimage, Lin.Map.preimage]]; sites

theorem act_times (f : K.Map ι κ) (M : K.Mod ι) (I : K.Mod Unit) (x : Lies U I) (o : On Uᶜ f.graph := by sites) (h : Lies Uᶜ M := by sites) :
    f.act (I • M) = I • f.act M := by
  have e M : f.act M = (sub f.graph).relImage M := by simp [Lin.Map.act, Lin.Map.image]
  rw [e M, smul_relImage, ← e, left_eq_inf]
  simpa using (act_mono f (by simpa using smul_le_span_pow I M)).trans (act_pow_le f (span I))

theorem exists_projector (X : K.Sub κ) : ∃ e : K.Map κ κ, e.comp e = e ∧ e.range = X ∧ e.act (ball 0) = lat X := by
  obtain ⟨D, t, d⟩ := exists_integral_compl (le_top : X ≤ ⊤)
  have c : IsCompl X D := ⟨disjoint_of_red d, codisjoint_iff.2 t⟩
  refine ⟨projAlong c, DFunLike.ext _ _ (by simp), by simp [image_projAlong], (act_projAlong c ?_).trans (inf_comm ..)⟩
  simpa [t, lat, inf_comm] using (lat_sup (red_sup_of_disjoint d)).symm

theorem exists_basis (ι : Type) [Finite ι] {M : K.Mod κ} (w : M ≲ ball 0) (r : rk (span M) ≤ Nat.card ι) (c : U.Countable) (o : Lies Uᶜ M := by sites) :
    ∃ (f : K.Map ι κ) (X : _), On Uᶜ f.graph ∧ On Uᶜ X ∧ rk X = rk (span M) ∧ f.act (lat X) = M ∧ f.act (ball 0) = M := by
  obtain ⟨a, -, m⟩ := exists_act_lat (A := span M) (M := M) (core_eq_bot w) rfl
  obtain ⟨e, i, k, l⟩ := exists_projector (span M)
  obtain ⟨u, d, h⟩ := Filling.Limit.exists_retract (f := (1 : K.Map ι ι)) i (by simp) (l.trans_le (lat_le_ball _)) (by simp) (by simpa [k])
  have y : (a.comp d).act (ball 0) ≤ M := by rw [← h.left_down, act_comp, act_comp]; grw [h.down_le, l, m]
  have x : M ≤ (a.comp d).act (lat u.range) := by
    rw [← m, ← l, ← h.down_up, act_comp, act_comp]; gcongr; exact le_inf (by simpa using le_sub_span (u.act (ball 0))) h.up_le
  have z := act_mono (a.comp d) (lat_le_ball u.range)
  obtain ⟨S, s, n, o⟩ := Lies.exists_countable o
  obtain ⟨T, t, v⟩ := Site.exists_large ((eventually_on (a.comp d).graph).and (eventually_on u.range))
  obtain ⟨g, fix, b⟩ := exists_perm_disjoint n t c (Set.subset_compl_iff_disjoint_left.1 s)
  have v := v.imp (fun v => On.mono (On.image v g) b.subset_compl_left) fun v => On.mono (On.image v g) b.subset_compl_left
  refine ⟨(perm g).onMap (a.comp d), perm g u.range, by rw [← Hom.map_graph]; exact v.1, v.2, ?_, ?_, ?_⟩
  · rw [(perm g).rk_eq, ← k]; refine le_antisymm ?_ ?_
    · rw [← h.up_right, Lin.Map.range, Lin.Map.image_comp]; exact u.rk_image_le _
    · rw [← h.down_up, Lin.Map.range, Lin.Map.image_comp]; exact d.rk_image_le _
  · simpa [move_act, Lies.fixed o fix] using congr(move g $((z.trans y).antisymm x))
  · simpa [move_act, Lies.fixed o fix] using congr(move g $(y.antisymm (x.trans z)))

open Cover.Rational in
theorem _root_.SteinbergForms.Cover.Rational.Spanned.move {k : SubField K} {M : K.Mod κ} (g) : Spanned k M → Spanned k (ValuedField.move g M) := fun ⟨_, i, b, m, e⟩ =>
  ⟨_, i, (perm g).onMap b, by rw [← Hom.map_graph]; exact k.perm_mem g m, by simpa [move_act] using congr(ValuedField.move g $e)⟩

theorem exists_summand {k k₀ : SubField K} (h : Cover.Rational.Split k k₀) {f : K.Map ι κ} (m : k f.graph) : ∃ X, k X ∧ rk X = rk f.range ∧ f.act (lat X) = f.act (ball 0) := by
  obtain ⟨_, m, i⟩ := (h.rich.range h.emb).exists_isCompl (h.rich.value_mem_overfield h.extends (fun _ _ _ => h.emb.range_self) trivial (h.le_old (Class.HasMap.preimage m (Class.bot _))))
  obtain ⟨C, c, rfl⟩ := (PartialFieldEmb.range_apply _).1 m
  replace i : IsCompl (red f.ker) (red C) := i
  refine ⟨C, h.le c, by have := f.rk_exact ⊤; have := rk_add_of_isCompl (isCompl_of_red i); simp_all; linarith, ?_⟩
  rw [← lat_top, ← (isCompl_of_red i).sup_eq_top, lat_sup (red_sup_of_disjoint i.1), act_sup, right_eq_sup]
  exact (act_mono f (lat_le_sub _)).trans (by rw [act_sub, Lin.Map.image_preimage]; simp)

theorem _root_.SteinbergForms.Cover.Rational.Spanned.exists_basis {k k₀ : SubField K} {M : K.Mod κ} (s : Cover.Rational.Spanned k M) (h : Cover.Rational.Ground k k₀) (ι : Type) [Finite ι]
    (r : rk (span M) ≤ Nat.card ι) (c : U.Countable) (o : Lies Uᶜ M := by sites) :
    ∃ (f : K.Map ι κ) (X : _), k f.graph ∧ k X ∧ On Uᶜ f.graph ∧ On Uᶜ X ∧ rk X = rk (span M) ∧ f.act (lat X) = M ∧ f.act (ball 0) = M := by
  obtain ⟨_, _, b, m, e⟩ := s
  obtain ⟨C, mC, rC, eC⟩ := exists_summand h.1 m
  obtain ⟨u, mu, eu⟩ := h.exists_basis (ι := ι) mC (by simpa [rC, ← e] using r)
  replace e : (b.comp u).act (ball 0) = M := by rw [act_comp, eu, eC, e]
  obtain ⟨X, mX, rX, eX⟩ := exists_summand h.1 (Class.HasMap.comp m mu)
  obtain ⟨S, s, n, o⟩ := Lies.exists_countable o
  obtain ⟨T, t, v⟩ := Site.exists_large ((eventually_on (b.comp u).graph).and (eventually_on X))
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint n t c (Set.subset_compl_iff_disjoint_left.1 s)
  refine ⟨(perm g).onMap (b.comp u), perm g X, ?_⟩
  rw [← Hom.map_graph]
  exact ⟨k.perm_mem g (Class.HasMap.comp m mu), k.perm_mem g mX, On.mono (On.image v.1 g) d.subset_compl_left, On.mono (On.image v.2 g) d.subset_compl_left,
    by simp [rX, ← e, Lin.Map.image_comp], by simpa [move_act, Lies.fixed o fix] using congr(ValuedField.move g $(eX.trans e)), by simpa [move_act, Lies.fixed o fix] using congr(ValuedField.move g $e)⟩

theorem preimage_sup_pow (f : K.Map ι κ) (A : K.Sub κ) (Z : K.Sub Unit) (z : On U Z) (o : On Uᶜ f.graph := by sites) (h : On Uᶜ A := by sites) :
    f.preimage (A ⊔ Z.pow κ) ≤ f.preimage A ⊔ Z.pow ι := by
  have e := inf_sup_pow (X := A.comap (.snd : Mat (ι ⊕ κ) κ)) (X' := f.graph) (Q := Z) (by sites) (by sites)
  simp only [Lin.Map.preimage, relPreimage]
  rw [comap_sup_pow (by sites)]
  refine (map_mono _ ((inf_le_inf_left _ le_sup_left).trans e.ge)).trans ?_
  rw [Lin.Sub.map_sup]; exact sup_le_sup_left (map_le_iff.2 (pow_le_comap _ _)) _

@[simp] theorem preact_id (M : K.Mod ι) : (1 : K.Map ι ι).submodulePreimage M = M := eq_of_forall_le_iff fun _ => by rw [← act_le_iff]; simp

theorem preact_comp (f : K.Map ι κ) (g : K.Map κ m) (M) : (g.comp f).submodulePreimage M = f.submodulePreimage (g.submodulePreimage M) := eq_of_forall_le_iff fun _ => by simp only [← act_le_iff, act_comp]

theorem torsion {M J : K.Mod ι} {s} (a : M ≤ ball s) (b : ball θ ≤ J) : M ≲ J := Within.mono (by simp) a b

theorem product_le_ball {M : K.Mod ι} {X : K.Mod m} (a : M ≤ ball θ) (b : X ≤ ball 0) (h : Apart M X := by sites) : M ⊡ X ≤ ball θ := by
  have ⟨S, _, x, y⟩ := h
  exact (product_mono a b).trans (by simp)

theorem within_left {M : K.Mod (ι × m)} {J : K.Mod ι} (a : M ≤ ball 0) (b : ball θ ≤ J) : M ≲ J.left m := torsion a ((ball_left θ).ge.trans (left_mono b))

theorem frk_eq_rk_of_within_ball (M : K.Mod ι) (w : M ≲ ball 0 := by within) : frk M = rk (span M) := by rw [eq_len, len_twist_self M zero_le_one, one_mul]

theorem len_self_inf (M J : K.Mod ι) : len M (M ⊓ J) = len M J := by rw [inf_comm, len_inf_of_le le_rfl]

theorem preact_left (f : K.Map ι κ) (M : K.Mod κ) : (f.left m).submodulePreimage (M.left m) = (f.submodulePreimage M).left m := by ext; simp [mem_preact]

theorem len_lat_smul (W : K.Sub Unit) (M J : K.Mod ι) (o : On U W) (a : Lies Uᶜ M := by sites) (b : Lies Uᶜ J := by sites) (w : M ≲ J := by within) :
    len (lat W • M) J = rk W * len M J := by
  have := len_smul_right (lat W) M J
  rwa [lat_smul (Y := J), len_inf_of_le (by simpa using smul_le_span_pow (lat W) M), eq_len, len_twist_self _ zero_le_one, one_mul, span_lat] at this

theorem lat_smul_product (W : K.Sub Unit) (M : K.Mod ι) (X : K.Mod m) (o : On U W) (a : Lies Uᶜ M := by sites) (b : Lies Uᶜ X := by sites) (h : Apart M X := by sites) :
    (lat W • M) ⊡ X = lat W • (M ⊡ X) := by
  rw [lat_smul, lat_smul, inf_product, ← Lax.map_pow, sub_product, tens, Hom.map_inf, ← inf_assoc, inf_right_comm, inf_eq_left.2 ((le_sub_span (M ⊡ X)).trans (sub.mono ?_))]
  · simp
  · simp [tens]

theorem len_le_add_lost {X M J J' : K.Mod ι} (l : X ≤ M) (j : J ≤ J') (w : M ≲ J := by within) : len X J ≤ len X J' + (len M J - len M J') := by
  have v := l.trans_within w
  rw [len_eq_of_le_right X j, len_eq_of_le_right M j]
  linarith [len_mono_left (inf_le_inf_right J' l) J (inf_le_left.trans_within w)]

end SteinbergForms.Canonical
