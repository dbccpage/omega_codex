import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.AdmissibleDigits
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Topology Legs.Exact
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α β γ : τ → Type} {Q : Width τ}

theorem rank_cast_le {α β : Type} [Fintype α] [Fintype β] (a : Matrix α β Fld) : (a.map datum.emb).rank ≤ a.rank := by
  classical
  let b := Module.finBasis Fld (LinearMap.range a.mulVecLin)
  let c (v) : LinearMap.range a.mulVecLin := ⟨_, Pi.single v 1, rfl⟩
  have : a = Matrix.of (fun u k => (b k).1 u) * Matrix.of fun k v => b.repr (c v) k := Matrix.ext fun u v => by
    simpa [c, Matrix.mul_apply, mul_comm, -Module.Basis.sum_repr] using congrArg (·.1 u) (b.sum_repr (c v)).symm
  nth_rw 1 [this]; rw [Matrix.map_mul]
  exact (Matrix.rank_mul_le_left ..).trans (Matrix.rank_le_card_width _) |>.trans (Fintype.card_fin _).le

theorem act_sub (R : Chart α) {a b} (h : Adic.Admissible a) (k : Adic.Admissible b) : (act W R fun i => a i - b i) = act W R a - act W R b := Matrices.act_sub _ _ h k

def Joins (R : Chart α) {i} (u v : α i) (x y : τ.BasisConfiguration i) : Prop := ∃ c, Set.EqOn x (R.emb i u c) R.sites ∧ Set.EqOn y (R.emb i v c) R.sites

@[simp] theorem joins_tens {R : Chart α} {S : Chart β} {d i} {u v : α i × β i} {x y} : Joins (R.tens S d) u v x y ↔ Joins R u.1 v.1 x y ∧ Joins S u.2 v.2 x y := by
  have e (x u c) : Set.EqOn x ((R.tens S d).emb i u c) (R.tens S d).sites ↔ Set.EqOn x (R.emb i u.1 c.1) R.sites ∧ Set.EqOn x (S.emb i u.2 c.2) S.sites := by
    simp +contextual [Set.EqOn, Chart.tens, or_imp, forall_and, Finset.disjoint_right.1 d]
  simp only [Joins, e]
  exact ⟨fun ⟨_, a, b⟩ => ⟨⟨_, a.1, b.1⟩, _, a.2, b.2⟩, fun ⟨⟨c, a⟩, d, b⟩ => ⟨(c, d), ⟨a.1, b.1⟩, a.2, b.2⟩⟩

theorem act_submatrix {R : Chart α} {S : Chart β} (e : ∀ i, β i → α i) (onto : ∀ i, (e i).Surjective) (sites : S.sites = R.sites)
    (joins : ∀ i u v x y, Joins S u v x y ↔ Joins R (e i u) (e i v) x y) (a) : (act W S fun i => (a i).submatrix (e i) (e i)) = act W R a :=
  congrArg (W.wide datum.emb).act (Chart.kernel_eq e (fun _ _ _ _ _ => and_congr (by rw [sites]) (joins ..)) (fun _ _ _ => rfl) fun i u v _ => ⟨onto i u, onto i v⟩)

variable [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (α i)] [∀ i, DecidableEq (β i)]

variable (W α) in
structure Factor where
  chart : Chart α
  full : act W chart (fun _ => 1) = 1
  small : Small α
  pos (i) : 0 < card (α i)
  tendsto : Tendsto (fun i => card (α i)) τ.𝒰 atTop

theorem frame_act (F : Frame W Q) {a} (h : Adic.Admissible a) : (F.act fun i => (a i).map datum.emb) = act W F.chart a := F.act_eq _ h

namespace Factor
variable (F : Factor W α) (G : Factor W β) {a : ∀ i, Matrix (α i) (α i) Fld} {b : ∀ i, Matrix (β i) (β i) Fld}

@[simps] def of (F : Frame W Q) : Factor W fun i => Fin (Q i) :=
  ⟨F.chart, by simpa [F.act_one] using (frame_act F .one).symm, inferInstance, by simpa using Q.pos, by simpa using Q.tendsto⟩

theorem disjoint_of {Q'} {F : Frame W Q} {G : Frame W Q'} (d : Disjoint F.sites G.sites) : Disjoint ((of F).chart.sites : Set Site) (of G).chart.sites := d

variable (W) in
theorem exists_fresh (Q : Width τ) {S : Set Site} (c : S.Countable) : ∃ F : Factor W fun i => Fin (Q i), Disjoint S F.chart.sites :=
  (Frame.exists_fresh Q W c).elim fun F d => ⟨of F, d⟩

@[simps] def tens (d : Disjoint (F.chart.sites : Set Site) G.chart.sites) : Factor W fun i => α i × β i where
  chart := F.chart.tens G.chart (Finset.disjoint_coe.1 d)
  full := by simpa [act, op] using ((W.wide datum.emb).act_tens F.chart G.chart (Finset.disjoint_coe.1 d) .one .one).trans (congrArg₂ _ F.full G.full)
  small := have := F.small; have := G.small; inferInstance
  pos i := by simp [F.pos, G.pos]
  tendsto := tendsto_atTop_mono (fun i => by simpa using Nat.le_mul_of_pos_left _ (F.pos i)) G.tendsto

theorem act_tens (d) (h : Adic.Admissible a) (k : Adic.Admissible b) : (act W (F.tens G d).chart fun i => a i ⊗ₖ b i) = act W F.chart a * act W G.chart b :=
  (W.wide datum.emb).act_tens _ _ (Finset.disjoint_coe.1 d) h k

theorem act_left (d) (h : Adic.Admissible a) : (act W (F.tens G d).chart fun i => a i ⊗ₖ 1) = act W F.chart a := by rw [act_tens F G d h .one, G.full, mul_one]

theorem act_right (d) (h : Adic.Admissible b) : (act W (F.tens G d).chart fun i => 1 ⊗ₖ b i) = act W G.chart b := by rw [act_tens F G d .one h, F.full, one_mul]

def width : Width τ := ⟨_, F.pos, F.small.poly, F.tendsto⟩

def equiv (i) : Fin (F.width i) ≃ α i := (Fintype.equivFin (α i)).symm

theorem exists_frame : ∃ G : Frame W F.width, G.sites = F.chart.sites ∧ 
    ∀ a : ∀ i, Matrix (α i) (α i) Fld, (act W G.chart fun i => Matrix.submatrix (a i) (F.equiv i) (F.equiv i)) = act W F.chart a := by
  have k := act_submatrix (W := W) (R := F.chart) (S := F.chart.comap fun i => (F.equiv i).toEmbedding) (F.equiv ·) (fun i => (F.equiv i).surjective) rfl fun _ _ _ _ _ => .rfl
  obtain ⟨G, g⟩ := Frame.exists_of_chart W (F.chart.comap fun i => (F.equiv i).toEmbedding) <|
    (W.extends_rat datum.emb (Rat.castHom _) _ .one).symm.trans (by simpa [act, op] using (k _).trans F.full)
  exact ⟨G, by rw [Planes.Frame.sites, g]; rfl, g ▸ k⟩

theorem rk_le (h : Adic.Admissible a) {c : ℝ} (l : ∀ᶠ i in τ.𝒰, (a i).rank ≤ c * card (α i)) : rk (act W F.chart a).range ≤ c := by
  obtain ⟨G, -, g⟩ := F.exists_frame
  have s := h.submatrix (F.equiv ·) (F.equiv ·)
  have := Acts.Faithful.ratio_rank (𝒜 := G.toActs) (.block _) (.block _) (Entries.of_admissible datum.emb s)
  rw [Acts.op_block, frame_act G s, g] at this
  exact le_of_tendsto this (l.mono fun i l => (div_le_iff₀ (F.width.cast_pos i)).2 (le_trans (Nat.cast_le.2 ((rank_cast_le _).trans (Matrix.rank_submatrix ..).le)) l))

end Factor
end RankTwoForms.Integers.Frobenius
