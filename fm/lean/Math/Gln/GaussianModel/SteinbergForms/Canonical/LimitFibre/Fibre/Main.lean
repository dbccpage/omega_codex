import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Sections
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.DiagonalLimits

noncomputable section
namespace SteinbergForms.Canonical.Sequence
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.Limit Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V) {D E : Divisor n} {t : ℝ} {S : Set Site}

theorem ore : 𝒴.forms.Ore := 𝒴.source.ore 𝒴.sections limits units

abbrev fibre : Fibre n V.K where
  toFrames := (Source.localise (Y := 𝒴.source) 𝒴.ore).frames
  gauss := Source.vertex _ ()
  gauss_metric := rfl
  gauss_height _ _ := rfl
  gauss_lattice _ := by simp only [Source.lattice_eq, Source.frame_eq]
  graded := by
    have e (D f) : (Source.localise (Y := 𝒴.source) 𝒴.ore).frames.part D (.mono .coord f) = 𝒴.source.frames.part D (.mono .coord f) :=
      congrArg Lin.Map.range (Source.localise_act _ (𝒴.forms.one_mem (by
        rw [sub_sub_cancel]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (by simp))) .one)
    exact ⟨by simpa only [e] using 𝒴.graded.distrib, by simpa only [e, Source.lattice_eq] using 𝒴.graded.saturated⟩
  sections := Source.localise_sections _ 𝒴.sections
  limit := Source.localise_saturated _ limits units

variable {𝒴}

theorem move_mem {m : ∀ i, _} (k : ∀ i, (𝒴.Y i).Keeps (m i)) {f} : f ∈ 𝒴.forms.forms D → (f ∘ fun x i => m i (x i)) ∈ 𝒴.forms.forms D
  | ⟨⟨S, c, o⟩, t, _, r, h⟩ => ⟨⟨S, c, fun _ => o _⟩, t, _, r.move k, (tendsto_move k).eventually h⟩

theorem exists_like {f} (h : f ∈ 𝒴.fibre.forms D) : ∃ a : 𝒴.Fun, (∀ i, a i ∈ (𝒴.Y i).ring) ∧ ∀ (s t) {m : ∀ i, _}, (∀ i, (𝒴.Y i).Keeps (m i)) →
    (∀ᶠ x in 𝒴.mean.ae, Tendsto (fun i => lenIn (s * M i) (t * M i) (a i (m i (x i))) / M i) 𝒰 (𝓝 (lenIn s t (f fun i => m i (x i))))) ∧
      Tendsto (fun i => (𝒴.Y i).gauss.length (s * M i) (t * M i) (a i) / M i) 𝒰 (𝓝 (𝒴.mean fun x => lenIn s t (f fun i => m i (x i)))) := by
  obtain ⟨-, p, u, q, ⟨-, _, a, r, c⟩, e⟩ := h
  refine ⟨a, r.ring, fun s t m k => (and_iff_left_of_imp fun h => ?_).2 (ae_le (((tendsto_move k).eventually (c.and (u.lattice_eq e))).mono fun x h => ?_))⟩
  · exact (tendsto_mean (f := fun i y => lenIn (s * M i) (t * M i) (a i (m i y)) / M i)
      (fun i y => (abs_of_nonneg (𝒴.lenIn_div s t _).1).trans_le (𝒴.lenIn_div s t _).2) h).congr fun i =>
        (mean_div ..).trans (congrArg (· / _) ((k i).length _ _ (r.ring i).choose_spec))
  · rw [lenIn, h.2]; exact h.1.tendsto 𝒴.scaled s t

theorem keeps {m : ∀ i, _} (k : ∀ i, (𝒴.Y i).Keeps (m i)) : 𝒴.fibre.Keeps fun x i => m i (x i) where
  tendsto := tendsto_move k
  mem := fun ⟨⟨S, c, o⟩, _, u, _, q, e⟩ => ⟨⟨S, c, fun _ => o _⟩, _, ⟨move_mem k u.mem, (tendsto_move k).eventually u.unit⟩, _, move_mem k q, (tendsto_move k).eventually e⟩
  length s t h := let ⟨_, _, h⟩ := exists_like h; tendsto_nhds_unique (h s t k).2 (h s t fun _ => .id).2

theorem mixes {k ε} {m : ∀ i, Fin (k + 1) → _} (h : ∀ i j, (𝒴.Y i).Keeps (m i j)) (e : ∀ i, (𝒴.Y i).Mixes ε (m i)) : 𝒴.fibre.Mixes ε fun j x i => m i j (x i) := by
  intro D f mem s t
  obtain ⟨a, r, T⟩ := exists_like mem
  refine le_of_tendsto' (tendsto_mean (C := |t - s|) (f := fun i y => |(∑ j, lenIn (s * M i) (t * M i) (a i (m i j y)) / M i) / (k + 1) -
    (𝒴.Y i).gauss.length (s * M i) (t * M i) (a i) / M i|) (fun i y => ?_) ((eventually_all.2 fun j => (T s t (h · j)).1).mono fun x h =>
      (((tendsto_finsetSum _ fun j _ => h j).div_const _).sub (T s t fun _ => .id).2).abs)) fun i => ?_
  · have A := (Weight.uniform (Fin (k + 1))).mem_Icc fun j => 𝒴.lenIn_div s t (a i (m i j y))
    have B := (𝒴.Y i).gauss.mean.mem_Icc fun y => 𝒴.lenIn_div s t (a i y)
    rw [Weight.uniform_apply, Fintype.card_fin, Nat.cast_succ] at A; rw [mean_div] at B
    rw [abs_abs, abs_le]; constructor <;> linarith [A.1, A.2, B.1, B.2]
  · have p := 𝒴.pos i
    simp only [← Finset.sum_div, div_right_comm _ (M i), ← sub_div, abs_div, abs_of_pos p]
    have := e i _ _ (r i).choose_spec (s * M i) (t * M i)
    rw [← sub_mul, abs_mul, abs_of_pos p, ← mul_assoc, ← div_le_iff₀ p] at this
    simpa using this

variable (𝒴) in
def limit : 𝒴.Limit where
  toFibre := 𝒴.fibre
  pt := .refl _
  mean_eq := rfl
  ord_eq := rfl
  height_eq := rfl
  unit_eq := rfl
  dim_eq := 𝒴.dim_eq
  sites_eq := rfl
  large_of h := large_of fun _ k i => (𝒴.Y i).gauss.ae_le ((k i).tendsto (h i))
  exists_form h o := (h.exists_form o).imp fun _ => And.imp_left Forms.isFraction
  fraction {J _ D f S} c h := by
    have := Fintype.ofFinite J
    obtain ⟨p, u, o, H⟩ := 𝒴.ore.exists_denominator c (h · |>.1.mem) (h · |>.2)
    choose q m off e using H
    obtain ⟨w, v, o', ⟨b, rb, cb⟩, W⟩ := exists_unit (𝒴 := 𝒴) .univ (D := fun j : Option J => j.elim 0 D) (f := fun j => j.elim p q) c
      (Option.rec (u.integral (Y := 𝒴.source.frames) _) fun j => Source.integral_of_fraction (Y := 𝒴.source) 𝒴.ore
        ((Fibre.integral_iff (Y := 𝒴.fibre)).2 (h j).1) u (m j) (e j)) (Option.rec o off)
    choose a r k using fun j => W j (Finset.mem_univ j)
    obtain ⟨b, x, y, z⟩ := (r none).exists_off (k none) c (u.mul v).mem (o.mul o')
    refine ⟨p * w, b, ⟨Forms.isFraction (u.mul v).mem, (u.mul v).unit⟩, o.mul o', x, z, y, fun j => ?_⟩
    obtain ⟨b, x, y, z⟩ := (r (some j)).exists_off (k _) c (𝒴.forms.mul_mem (m j) v.mem) ((off j).mul o')
    exact ⟨b, x, z, (y.and (e j)).mono fun _ h => by simpa [← mul_assoc, ← h.2] using h.1⟩
  tends_act {D E t f a} z h k c := by
    have g (i) : Good (𝒴.Y i) (E - D) (t * M i) (a i) := .of_vanishes (h i).1 ((h i).2.mono (𝒴.subset_sites i)) (by rw [z, sub_zero])
    obtain ⟨b, m, o, d⟩ := (Regular.of_mem (g · |>.1) (g · |>.3)).exists_form (h · |>.2)
    have e : 𝒴.fibre.act D E f = 𝒴.source.act D E b := (𝒴.fibre.gauss.act_congr k ⟨Forms.isFraction m, o⟩ (𝒴.fibre.gauss.eq_of_ae k.mem (Forms.isFraction m)
      ((c.and (ae_le d)).mono fun _ h => h.1.unique h.2))).trans (Source.localise_act _ m o)
    exact e ▸ (Sequence.tends_act g d (h · |>.2)).congr fun i => (𝒴.plain i).act_eq _ (z i)
  tends_jet E z := (𝒴.tends_jet _ E).congr fun i => (𝒴.plain i).jet_eq _ (z i)
  goes_value {_ _ _ f} r o m off c := by
    obtain ⟨b, k, p, d⟩ := r.exists_form o
    have e : 𝒴.fibre.gauss.value f = 𝒴.value b := congrFun (((Source.localise (Y := 𝒴.source) 𝒴.ore).value_congr ⟨_, m⟩ ⟨_, Forms.isFraction k⟩ off p
      ((c.and d).mono fun _ h => h.1.unique h.2)).trans (Source.ratio_eq 𝒴.ore k p)) ()
    exact e ▸ r.goes d o
  keeps := keeps
  mixes := mixes

end SteinbergForms.Canonical.Sequence
