import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.ValuedApproximation
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.SubmodulesOverSubfield

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Integers Lin.Sub Filter Topology
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem onMap_diag apply_diag hasMap_diag)

variable {k K : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {j : SitedFieldEmbedding k K} {C : SubField K} {ι κ : Type} [Finite ι] [Finite κ]
  {H : Set Site} {s t θ : ℝ} {p : K.Map Unit Unit} {S M : K.Mod ι} {A X : K.Sub ι}

theorem red_sup_const (u : IsTrivialValuationOn j) {X Y : K.Sub ι} : j.range X → j.range Y → red (X ⊔ Y) = red X ⊔ red Y := by
  rintro ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩
  simpa [← Lin.Sub.sup_eq_map] using red_map_of_test (θ := 1) (f := .fst + .snd) (X := j (X.prod Y)) (by rw [u one_pos, ← Hom.map_map]; exact (j.rk_eq _).le)

theorem isValued_of (u : IsTrivialValuationOn j) (m : j.range ≤ C) (o : C ≤ old j.range) (z : ∀ t, C (scalarRel t : K.Sub (Unit ⊕ Unit))) : IsValued C :=
  ⟨⟨_, m, j.rich_range, o, fun _ _ _ _ => red_sup_const u⟩, fun {t} _ => ⟨_, _, _, z t, by rw [← twist_eq_relImage]; simp⟩⟩

theorem isOriginal_scalarRel_of_rich (r : C.Rich) (t) : old C (scalarRel t : K.Sub (ι ⊕ ι)) := exchangeable_of_dist_turn_perm_lt fun g ε e => ⟨relOfMat 1, C.relOfMat, by
  have (X : K.Sub (ι ⊕ ι)) : turn (relOfMat 1) X = X := by 
    have e (a b : K.M) : (Sum.elim (fun _ => a) fun _ => b) ∈ (relOfMat 1 : K.Sub (Unit ⊕ Unit)) ↔ a = b := by change Lin.Sub.Rel _ _ _ ↔ _; simp [funext_iff]
    ext; simp only [mem_turn, e, ← funext_iff, exists_eq_right]
  simpa [this]⟩

theorem exists_compl_lead (u : IsTrivialValuationOn j) (m : ModOver (old j.range) M) (c : H.Countable) (o : Lies Hᶜ M) (t) :
    ∃ X, On Hᶜ (j X) ∧ IsCompl (lead t M) (red (j X)) := by
  obtain ⟨A, a, e⟩ := (isValued_of u le_baseConstantPart le_rfl (isOriginal_scalarRel_of_rich j.rich_range)).exists_red_eq_lead t m
  let σ := (red.toPPoint j.range).toPartialFieldEmb fun _ _ X Y x y => by simp [← red_sup_const u x y]
  have r := j.rich_range
  obtain ⟨_, ⟨_, ⟨X, -, rfl⟩, rfl⟩, i⟩ := (r.range σ).exists_isCompl
    (r.value_mem_overfield (y := red.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩ (fun _ _ X x => ⟨X, x, rfl⟩) trivial a)
  obtain ⟨T, l, cT, on⟩ := Lies.exists_countable o
  obtain ⟨U, cU, x⟩ := exists_on (j X)
  obtain ⟨g, f, d⟩ := exists_perm_disjoint cT cU c (Set.subset_compl_iff_disjoint_left.1 l)
  have i : IsCompl (lead t M) (red (j X)) := e ▸ i
  refine ⟨perm g X, by rw [j.map_perm]; sites, ?_⟩
  rw [← Lies.fixed on f, lead_move, j.map_perm, red.map_perm]
  exact .of_eq (by rw [← Hom.map_inf, i.inf_eq_bot]; simp) (by rw [← Hom.map_sup, i.sup_eq_top]; simp)

theorem sub_diag (x) : sub.onMap (diag ι p) x = fun i => sub.onMap p (fun _ => x i) () := by simp [diag_apply]

theorem act_diag_ball (h : p.act (ball 0) ≤ ball 0) (t) : (diag ι p).act (ball t) ≤ ball t := by
  have : (diag ι p).act (ball 0) ≤ ball 0 := act_le_iff.2 fun x m => (mem_preact _).2 <| mem_ball_iff.2 fun i => by
    simpa only [sub_diag] using h ((mem_act _).2 ⟨_, mem_ball_iff.1 m i, rfl⟩)
  grw [act_ball, this]; simp

theorem image_diag_le (i : Indep A p.graph) : (diag ι p).image A ≤ A := Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (diag_mem i m)

theorem diag_comm {f : K.Map ι κ} (i : Indep f.graph p.graph) : (diag κ p).comp f = f.comp (diag ι p) := Lin.Map.ext fun x => (apply_diag i x).symm

theorem diag_ofMat (p : K.Map Unit Unit) (f : Mat ι κ) : (diag κ p).comp (.ofMat f) = (Lin.Map.ofMat f).comp (diag ι p) :=
  diag_comm (On.indep_compl (S := ∅) (by rw [Lin.Map.graph_ofMat]; exact Class.relOfMat _) (by simp))

theorem act_lat_le {f : K.Map ι κ} {B} (i : f.act (ball 0) ≤ ball 0) (l : f.image X ≤ B) : f.act (lat X) ≤ lat B :=
  le_lat_iff.2 ⟨by simpa, (act_mono _ (lat_le_ball _)).trans i⟩

structure Faithful (C : SubField K) (s : ℝ) (p : K.Map Unit Unit) : Prop where
  pos : 0 < s
  integral : p.act (ball 0) ≤ ball 0
  len_le {S : K.Mod Unit} : ModOver C S → S ≤ ball 0 → p.act S ≤ ball s → len S (ball s) ≤ s * s

namespace Faithful
variable (h : Faithful C s p)
include h

protected theorem perm (g) : Faithful C s ((perm g).onMap p) := by
  refine ⟨h.pos, by rw [← move_ball g, ← move_act]; gcongr; exact h.integral, fun {S} m l z => ?_⟩
  rw [← move_move_inv g S, ← move_act, move_le_ball] at z
  rw [← len_move g⁻¹, move_ball]
  exact h.len_le (ModOver.move _ m) (move_le_ball.2 l) z

theorem len_pow (m : ModOver C S) (l : S ≤ ball 0) (z : (diag ι p).act S ≤ ball s) : len S (ball s) ≤ Nat.card ι * (s * s) := by
  have := Fintype.ofFinite ι
  let T := Finset.univ.sup fun i => S.map (.pull fun _ : Unit => i)
  have b : T ≤ ball 0 := Finset.sup_le fun _ _ => map_le_ball _ l
  have le : S ≤ T.pow ι := fun x m => mem_pow.2 fun i => Finset.le_sup (f := fun i => S.map (.pull fun _ : Unit => i)) (Finset.mem_univ i) (mem_map.2 ⟨x, m, by simp [Function.comp_def]⟩)
  grw [len_mono_left le (ball s), ← ball_pow, ValuedField.len_pow T (ball s), h.len_le ((ModOver C).finsetSup fun _ _ => (ModOver C).map m) b]
  refine act_le_iff.2 (Finset.sup_le fun i _ => map_le_iff.2 fun x m => ?_)
  simpa [diag_apply, mem_preact, Function.comp_def] using mem_ball_iff.1 (z ((mem_act _).2 ⟨x, m, rfl⟩)) i

theorem rk_fib_le (v : IsValued C) (m : ModOver C S) (l : (diag ι p).act S ≤ M) (x : C X) (o : Indep X p.graph) (i : IsCompl (lead s M) (red X)) :
    rk (fib S) ≤ rk (lead s M) + Nat.card ι * s := by
  have pos := h.pos
  have b : S ⊓ ball 0 ⊔ ball s ≤ ball 0 := sup_le inf_le_right (ball_le_ball pos.le)
  have small := h.len_pow (S := (S ⊓ ball 0 ⊔ ball s) ⊓ lat X) (Class.inf _ (Class.sup _ (Class.inf _ m ModOver.ball_zero) (v.modOver_ball s)) (ModOver.lat x))
    (inf_le_of_left_le b) <| le_trans (b := (M ⊔ ball s) ⊓ lat X)
      (le_inf (by grw [inf_le_left, inf_le_left, act_sup, l, act_diag_ball h.integral]) (by grw [inf_le_right, act_lat_le (act_diag_ball h.integral 0) (image_diag_le o)])) <| by
    refine (le_sup_ball_of_lead (Z := ⊥) (t := s) bot_le fun u lt => ?_).trans (by simp)
    grw [lead_inf_le, lead_sup_ball _ lt, lead_mono lt.le (le_refl M), lead_le_red_span u (lat X)]; simp [i.inf_eq_bot]
  have r := congr(rk $i.sup_eq_top + rk $i.inf_eq_bot)
  have split := len_split (lat X) (le_sup_right : ball s ≤ S ⊓ ball 0 ⊔ ball s)
  have all := len_eq_of_le_left (lat_le_ball X) (ball s)
  have low := mul_rk_lead_le S pos.le
  rw [len_lat_ball _ pos.le, len_ball_ball pos.le, sup_comm] at all
  rw [len_sup_of_le le_rfl] at split
  simp [rk_sup_add_inf] at r low
  exact le_of_mul_le_mul_left (by nlinarith [len_mono_left b (ball s ⊔ lat X)]) pos

variable (v : IsValued C) (u : IsTrivialValuationOn j) (le : j.range ≤ C) (c : H.Countable) (o : On H p.graph)
include v u le c o

theorem rk_lead_le (m : ModOver C S) (a : ModOver (old j.range) M) (off : Lies Hᶜ M) (l : (diag ι p).act S ≤ M) (t) :
    rk (lead t S) ≤ rk (lead (t + s) M) + Nat.card ι * s := by
  obtain ⟨X, x, i⟩ := exists_compl_lead u a c off (t + s)
  simpa [fib_twist, lead_twist, add_comm s] using h.rk_fib_le (M := twist (-t) M) v (v.twist (-t) m) (by grw [act_twist, l]) (le ⟨X, trivial, rfl⟩)
    (show Indep (j X) _ by sites) (by simpa [lead_twist, add_comm s] using i)

theorem len_ball_le (m : ModOver C S) (a : ModOver (old j.range) M) (off : Lies Hᶜ M) (l : (diag ι p).act S ≤ M) (b : S ≤ ball 0) (b' : M ≤ ball 0) (z : 0 ≤ θ) :
    len S (ball θ) ≤ len M (ball θ) + (θ + 1) * Nat.card ι * s := by
  have pos := h.pos
  have int := (intervalIntegrable_rk_lead M (0 + s) (θ + s)).comp_add_right s
  simp only [add_sub_cancel_right] at int
  grw [len_ball_eq_integral b z, intervalIntegral.integral_mono_on z (intervalIntegrable_rk_lead ..) (int.add intervalIntegrable_const)
    fun t _ => h.rk_lead_le v u le c o m a off l t, intervalIntegral.integral_add int intervalIntegrable_const,
    intervalIntegral.integral_comp_add_right (fun t => rk (lead t M)), ← len_inf_ball_eq_integral _ (by linarith), len_mono_left (inf_le_left (a := M)) (ball (θ + s)),
    len_triangle M (ball θ) (ball (θ + s)), len_ball_ball (by linarith)]
  simp; linarith

theorem rk_le (x : C X) (a : old j.range A) (off : On Hᶜ A) (l : (diag ι p).image X ≤ A) : rk X ≤ rk A + Nat.card ι * s := by
  simpa using h.rk_lead_le v u le c o (ModOver.sub x) (ModOver.sub a) (by sites) (by rwa [act_sub, sub_le_sub_iff_le]) 0

theorem abs_test_le (x : C X) (a : old j.range A) (off : On Hᶜ A) (l : (diag ι p).image X ≤ A) (f : Mat ι κ) (z : 0 < θ) :
    |test θ f X - test θ f A| ≤ |rk X - rk A| + (θ + 1) * (Nat.card ι + Nat.card κ) / θ * s := by
  have pos := h.pos
  have l := act_lat_le (act_diag_ball h.integral 0) l
  have comm (S : K.Mod ι) : (diag κ p).act (S.map f) = ((diag ι p).act S).map f := by simp only [← act_ofMat, ← act_comp, diag_ofMat]
  have up := h.len_ball_le v u le c o (Class.map _ (f := f) (ModOver.lat x)) (Class.map _ (f := f) (ModOver.lat a)) (by sites) (by grw [comm, l])
    (map_le_ball _ (lat_le_ball _)) (map_le_ball _ (lat_le_ball _)) z.le
  have down := h.len_ball_le (S := lat X ⊓ (ball θ).comap f) (M := lat A ⊓ (ball θ).comap f) v u le c o (Class.inf _ (ModOver.lat x) (Class.comap _ (v.modOver_ball θ)))
    (Class.inf _ (ModOver.lat a) (Class.comap _ ((isValued_of u le_baseConstantPart le_rfl (isOriginal_scalarRel_of_rich j.rich_range)).modOver_ball θ))) (by sites)
    (le_inf (by grw [inf_le_left, l]) (map_le_iff.1 (by grw [← comm, map_le_iff.2 inf_le_right, act_diag_ball h.integral])))
    (inf_le_of_left_le (lat_le_ball _)) (inf_le_of_left_le (lat_le_ball _)) z.le
  have e (A : K.Sub ι) : len (lat A ⊓ (ball θ).comap f) (ball θ) = θ * (rk A - test θ f A) := by
    rw [mul_sub, mul_test, len_map f (lat A) (ball θ), ← len_lat_ball _ z.le, len_eq_of_le_right (lat A) (ball_le_comap f θ)]; ring
  rw [e, e] at down
  rw [← mul_test, ← mul_test] at up
  have : 0 ≤ (θ + 1) * Nat.card ι * s ∧ 0 ≤ (θ + 1) * Nat.card κ * s := ⟨by positivity, by positivity⟩
  refine abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left ?_ z, le_of_mul_le_mul_left ?_ z⟩ <;> rw [mul_add θ, ← mul_assoc θ, mul_div_cancel₀ _ z.ne'] <;>
    nlinarith [abs_nonneg (rk X - rk A), neg_abs_le (rk X - rk A)]

end Faithful

end SteinbergForms.Canonical.Model
