import Gln.GaussianModel.RankTwo.Planes.Codes.CongruentProblems
import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredBoxValues

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Pascal Shadow Filter Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {l : ℝ} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W (area τ)) {V : L.Div} {P : Board} [Heights]

namespace Grid
variable (Γ : Grid) {ν : Ideal FldInt} [Letters.Clear ν] (ℓ : Letters.Level ν) (P) [Basics]

theorem low_le_red (m : Modulus W V) : (Γ.rows τ P ℓ).low P.α P.s P.w F V ≤ red V (Γ.pascal F ℓ P) := iSup_le fun Φ => by
  refine Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((F.reduces _ _ ((Γ.rows τ P ℓ).entries m Φ)).mapsTo (X := ⊤) (fun x _ => ?_) x (by simp))
  exact Γ.range_le_pascal F ℓ Φ.space Φ.int ((Γ.rows τ P ℓ).adm Φ.small) (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)

theorem rk_cell_le (t) : rk ((Γ.pascal F ℓ P).map (.pull (t, ·))) ≤ Γ.unit P / Fintype.card (Γ.Tile ν) := by
  refine (rk_mono (Lin.Sub.map_le_iff.2 fun x h => Lin.Sub.mem_comap.2 (by rw [Mat.pull_app]; exact Lin.Sub.mem_pi.1 (Γ.pascal_le F ℓ P h) t)) :
    _ ≤ rk (F.sub (Γ.space τ ℓ P t))).trans ?_
  exact (F.rk_sub _ (by simpa only [Fintype.card_coe] using Γ.ratio_tile ℓ P t)).le

@[reducible] def code : Code L (Γ.Tile ν) F.sites where
  κ := Γ.Block P
  unit := Γ.unit P
  sub := Γ.pascal F ℓ P
  low V := ⨆ _ : Modulus W V, (Γ.rows τ P ℓ).low P.α P.s P.w F V
  unit_pos := Γ.unit_pos P
  on := (Γ.on_pascal F ℓ P).1
  bdl := (Γ.on_pascal F ℓ P).2
  rk_cell := Γ.rk_cell_le F P ℓ
  low_le _ := iSup_le (Γ.low_le_red F P ℓ)

theorem code_low (m : Modulus W V) : (Γ.code F P ℓ).low V = (Γ.rows τ P ℓ).low P.α P.s P.w F V := iSup_pos m

theorem redOn_low (V) : RedOn V F.sites ((Γ.code F P ℓ).low V) := by
  by_cases m : Modulus W V
  · rw [Γ.code_low F P ℓ m]; exact (RedOn.closed _).iSup_mem fun Φ => (F.redOn_op _ _ ((Γ.rows τ P ℓ).entries m Φ)).image (Class.top _)
  · simp [m]

variable {P}

theorem close [Congruences] (m : Modulus W V) {lip u h Q} (l : Γ.lip ≤ lip) (c : Letters.Linked W ν lip V h P Q u) :
    (Γ.code F P (ℓ * u)).Close (Γ.code F Q ℓ) V ((1 + 16 / Γ.side ^ (2 * fldDeg)) * h) := by
  have e (P) (ℓ : Letters.Level ν) (X : Marks _ F.sites V) : (Γ.code F P ℓ).test V X = Γ.test F V P ℓ X := by
    rw [Code.test, Γ.code_low F P ℓ m, test, Rows.test]; congr 2; ext; simp [marked]
  simpa only [Code.Close, e] using Γ.alike_linked F ℓ m l c

theorem ht_code (h : P.Bound l) : ht (Γ.pascal F ℓ P) / Γ.unit P ≤ digits Γ.side / Γ.side ^ (2 * fldDeg) / 2 * l ∧
    Sums W (Γ.code F P ℓ).loss (digits Γ.side / Γ.side ^ (2 * fldDeg) / 2 * l) := by
  obtain ⟨f, k, e⟩ := Γ.exists_spans W ℓ h
  have := Γ.side_pos
  let R := Γ.rows τ P ℓ
  have H := (F.ht_graph_le (a := R.mat f) (triSpace τ P) R.space e fun z => mul_nonneg (mul_nonneg (digits_nonneg _) h.pos.le) (W.infty_nonneg z)).trans_eq
    (show _ = digits Γ.side / Γ.side ^ (2 * fldDeg) / 2 * l * Γ.unit P by simp [rk_triSpace, unit]; field)
  have b := F.bdl_hasMap_op (a := R.mat f) (triSpace τ P) R.space k.adm
  have r {K : Lin} {ι κ : Type} [Finite ι] [Finite κ] (g : K.Map ι κ) : g.range = g.graph.map .snd := by simp [Lin.Map.image, Lin.Sub.relImage]
  have E := (k.pascal_eq F (triSpace τ P)).trans (r (F.op (triSpace τ P) R.space (R.mat f)))
  have n := Degrees.ht_nonneg (Bdl.inf b (Bdl.comap (f := .snd) Bdl.bot))
  refine ⟨(div_le_iff₀ (Γ.unit_pos P)).2 ?_, fun S V m d => ?_⟩
  · have := lenAt_liouville .snd 0 b; simp at this; rw [E]; linarith
  have o := lenAt_liouville .snd (∑ j ∈ S, V j) b
  rw [lenAt_sum _ _ (fun j k => (m j k).nonneg) d, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← E] at o
  simp only [Code.loss, ← mul_div_assoc, ← Finset.sum_div]
  refine (div_le_iff₀ (Γ.unit_pos P)).2 (((Finset.sum_le_sum fun j s => ?_).trans o).trans (by linarith [Degrees.ht_nonneg (Γ.code F P ℓ).bdl]))
  have m := m j s
  obtain ⟨d⟩ := nonempty_depth m
  obtain ⟨K, _, i⟩ := k.int
  have I := R.integral m k.int k.adm
  have := rk_mono (R.le_low F d P.s.pos P.w.pos (triSpace τ P) I K (i.mono fun _ h v => ⟨_, h v, fun _ => by simpa using d.dvd_zero⟩))
  rw [r, ← F.red_graph _ _ I, rk_map_red m.toPosDiv, div_le_iff₀ m.pos] at this
  rw [iSup_pos m]; linarith

end Grid
end RankTwoForms.Planes.Codes
