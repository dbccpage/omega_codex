import Gln.GaussianModel.RankTwo.MainComponent.Local.Jensen
import Gln.GaussianModel.RankTwo.MainComponent.Diagonal.EquationProducts

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset Filter Topology Scale Run
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {w : Weight P} {G : Grids K w} {𝒰 : Ultrafilter I} {N W : Fam K P I}
  {R : Run G 𝒰} {s s' S : R.RowSet} {t t' T : R.ColSet} {M X Z : R.Mod} {a a' b d k u x θ τ Θ : ℝ}

namespace Run

abbrev zeros (R : Run G 𝒰) (N : Fam K P I) (θ : ℝ) (s : R.RowSet) (T : R.ColSet) (Θ : ℝ) : R.Mod := R.each N (tw θ (R.of N.lat)) s T Θ

theorem le_zeros (i : s ≤ S) : tw θ (R.of N.lat) ⊔ R.van N S T Θ ≤ R.zeros N θ s T Θ := (sup_le_sup_left (van_mono i le_rfl le_rfl) _).trans le_each

theorem le_zeros' (i : t ≤ T) : tw θ (R.of N.lat) ⊔ R.van N S T Θ ≤ R.swap.zeros N θ t S Θ := by rw [← swap_van]; exact le_zeros (R := R.swap) i

theorem tw_sup_van : tw u (tw k M ⊔ R.van N S T Θ) = tw (u + k) M ⊔ R.van N S T (u + Θ) := funext₂ fun _ _ => by simp [tw, twist_twist]

end Run

namespace Grids.Plain
variable (h : G.Plain 𝒰 N a b)
include h

theorem near_row_tw (r : R.Row) (m : AtLeast R.l t (τ + b - θ)) (i : t ≤ T) (l : τ ≤ Θ) :
    (tw θ (R.of N.lat) ⊔ R.van N (one r) T Θ) ⊓ R.van N (one r) t τ ≼[R.row N] R.van N (one r) T τ := by
  refine .mono ?_ (inf_le_inf_right _ (sup_le_sup_left (van_level l) _)) le_rfl
  rw [sup_comm, sup_inf_assoc_of_le _ (van_mono le_rfl i le_rfl)]
  exact (Near.refl _).sup (((h.near_row (T := T) (Θ := τ - θ) r m.weaken).tw θ).mono (fun _ _ => by simp [tw]) (by simp [tw_van]))

theorem near_zeros (m : AtLeast R.l t (τ + b - θ)) (i : t ≤ T) (l : τ ≤ Θ) (n : AtMost R.l s x) :
    R.zeros N θ s T Θ ⊓ R.van N s t τ ≼[R.grid N] R.van N s T τ :=
  near_rows n fun r e => (h.near_row_tw r m i l).mono' <| e.mono fun _ e _ =>
    ⟨inf_le_inf (inf_le e) (Grid.van_mono _ (singleton_subset_iff.2 e) subset_rfl le_rfl), le_rfl⟩

end Grids.Plain

variable (G 𝒰 N W a a' b d) in
structure Grids.Negative : Prop where
  source : G.Plain 𝒰 N a b
  target : G.Plain 𝒰 W a' b
  lat_le : N.lat ≤ W.lat
  ker_le : N.ker ≤ W.ker
  rank : ∃ n > 0, ∀ᶠ i in 𝒰, w (N.familySample i).rank = n * w (W.familySample i).rank
  near {R : Run G 𝒰} (c : R.Col) {s τ} : 0 ≤ τ → AtLeast R.l s (τ + d) →
    R.of N.lat ⊓ R.van W ⊤ (one c) τ ⊓ R.van N s (one c) τ ≼[R.col N] R.van N ⊤ (one c) τ

structure Run.Big (R : Run G 𝒰) (S : R.RowSet) (T : R.ColSet) (x : ℝ) : Prop where
  rows : AtLeast R.l S x
  cols : AtLeast R.l T x
  bdd : ∃ y z, AtMost R.l S y ∧ AtMost R.l T z

namespace Grids.Negative
variable (h : G.Negative 𝒰 N W a a' b d)
include h

theorem unit {e p} (k : X ≼[R.scale W e p] Z) : X ≼[R.scale N e p] Z := fun ε q => by
  obtain ⟨n, p, r⟩ := h.rank
  filter_upwards [k _ (mul_pos q p), R.eventually (r.mono fun _ r => .of_forall fun _ => r)] with j k r
  exact ⟨k.1, k.2.trans_eq (by simp only [r]; ring)⟩

theorem van_le : R.van N s t Θ ≤ R.van W s t Θ := fun _ _ => Grid.van_le_van _ (h.ker_le _)

theorem pure (B : R.Big S T (Θ + a + a' + b)) (i : s ≤ S) (i' : t ≤ T) (m : AtLeast R.l s (Θ + d)) (m' : AtLeast R.l t (Θ + b - θ)) (p : 0 ≤ θ) (l : θ ≤ Θ) :
    (R.van N S T Θ ⊔ R.of N.lat) ⊓ (R.zeros W θ S T Θ ⊓ R.zeros N θ s T Θ ⊓ R.swap.zeros N θ t S Θ ⊓ R.van N S T θ) ≼[R.grid N]
      tw θ (R.of N.lat) ⊔ R.van N S T Θ := by
  have := h.source.fst_nonneg; have := h.source.snd_nonneg; have := h.target.fst_nonneg
  obtain ⟨_, _, bS, bT⟩ := B.bdd
  set Q := R.zeros W θ S T Θ ⊓ R.zeros N θ s T Θ ⊓ R.swap.zeros N θ t S Θ
  have q : tw θ (R.of N.lat) ⊔ R.van N S T Θ ≤ Q :=
    le_inf (le_inf ((sup_le_sup (fun _ _ => (twist θ).mono (h.lat_le _)) h.van_le).trans (le_zeros le_rfl)) (le_zeros i)) (le_zeros' i')
  rw [sup_inf_assoc_of_le _ (le_inf (le_sup_right.trans q) van_level), ← inf_assoc]
  refine (Near.of_le le_sup_right).sup <|
    h.source.purity (le_inf (fun _ _ => twist_le _ p) (le_sup_left.trans q)) inf_le_left l B.rows.weaken B.cols.weaken fun τ ⟨_, l⟩ => ?_
  obtain ⟨s', j, n, k⟩ := (B.rows.weaken (y := τ + a - θ)).exists_subset R.fine_rows (by linarith)
  obtain ⟨t', j', n', k'⟩ := (m'.weaken (y := τ + b - θ)).exists_subset R.fine_cols (by linarith)
  refine ⟨s', j, t', j'.trans i', .of_le n, .of_le n', ?_⟩
  generalize e : R.of N.lat ⊓ Q ⊓ R.van N s' t' τ = X
  obtain ⟨⟨D, ⟨z₁, z₂⟩, z₃⟩, v⟩ := by simpa only [Q, le_inf_iff] using e.ge
  have v : X ≼[R.grid N] R.van N S t' τ := by
    have := h.source.swap.near_zeros (R := R.swap) k j l (.of_le n')
    rw [swap_grid, swap_van, swap_van] at this
    exact this.mono (le_inf (z₃.trans fun _ _ => inf_mono (j' _)) v) le_rfl
  have image := ((Near.of_le z₁).inf (v.mono le_rfl h.van_le)).trans (h.unit (h.target.near_zeros k' (j'.trans i') l bS))
  have rows := ((Near.of_le z₂).inf (v.mono le_rfl (van_mono i le_rfl le_rfl))).trans (h.source.near_zeros k' (j'.trans i') l (bS.mono i))
  refine (((Near.of_le D).inf image).inf rows).trans (near_cols bT fun c e => ?_)
  have := (h.unit (h.target.near_col (S := ⊤) (Θ := τ) c B.rows.weaken)).mono (inf_le_inf_right _ (of_mono h.lat_le)) le_rfl
  refine ((((Near.of_le inf_le_left).inf this).inf_inf (.refl _)).trans (h.near c (by linarith) m.weaken)).mono' (e.mono fun j e ω => ?_)
  rw [← singleton_subset_iff] at e
  exact ⟨inf_le_inf (inf_le_inf_left _ (Grid.van_mono _ subset_rfl e le_rfl)) (Grid.van_mono _ subset_rfl e le_rfl), van_mono le_top le_rfl le_rfl j ω⟩

theorem pure_act {f : R.J → G.Ω → Op K} (B : R.Big S T (u + Θ + a + a' + b)) (i : s ≤ S) (i' : t' ⊔ t ≤ T) (m : AtLeast R.l s (u + Θ + d))
    (m' : AtLeast R.l (t' ⊔ t) (u + Θ + b - θ)) (p : 0 ≤ θ) (l : θ ≤ u + Θ)
    (F : ∀ᶠ j in R.l, ∀ ω, IsFunction (R.C j).sites ((R.C j).cone ω).ker (f j ω) ∧ (∀ r c, opImage (f j ω) (ball 0) ≤ ball u ⊔ sub (((R.C j).cone ω).ker r c)) ∧
      ∀ c ∈ t' j, opImage (f j ω) (ball 0) ≤ ball θ ⊔ sub (univ.inf (((R.C j).cone ω).ker · c)))
    (D : X ≼[R.grid N] R.of N.lat ⊔ R.van N S T Θ) (image : X ≼[R.grid N] tw θ (R.of W.lat) ⊔ R.van W S T Θ)
    (rows : X ≤ R.van N s T Θ) (cols : X ≤ R.van N S t Θ) (level : X ≤ R.van N S T θ) : act f X ≼[R.grid N] tw θ (R.of N.lat) ⊔ R.van N S T (u + Θ) := by
  have v {V s t} : act f (R.van V s t Θ) ≼[R.grid N] R.van V s t (u + Θ) :=
    .of_eventually ((F.and (R.on_ker V)).mono fun _ h ω => Grid.image_van_le _ h.2 (h.1 ω).1 fun r _ c _ => (h.1 ω).2.1 r c)
  have y (Y) : act f (R.of Y) ≼[R.grid N] R.of Y := .of_eventually ((F.and (R.lies Y)).mono fun _ h ω => (h.1 ω).1.image_le h.2)
  have sup {V M Z} (h : X ≼[R.grid N] M ⊔ R.van V S T Θ) (k : act f M ≼[R.grid N] Z) : act f X ≼[R.grid N] Z ⊔ R.van V S T (u + Θ) :=
    (h.act f).trans ((k.sup_sup v).mono (fun _ _ => opImage_sup.le) le_rfl)
  have new : act f (R.of N.lat) ≼[R.grid N] R.swap.zeros N θ t' S (u + Θ) := .of_eventually <| (F.and (R.lies N.lat)).mono fun j h ω => Finset.le_inf fun c m =>
    (opImage_le_twist_sup (h.1 ω).1.on (by have := ((R.C j).cone ω).on_ker; sites) h.2 ((h.1 ω).2.2 c m)).trans (sup_le_sup_left ((R.C j).swap.ker_le_van c) _)
  refine .trans (.inf (sup_comm _ (R.van N S T _) ▸ sup D (y _)) (.inf (.inf (.inf ?_ ?_) ?_) ?_)) (h.pure B i i' m m' p l)
  · exact (sup image (y fun i => twist θ (W.lat i))).mono le_rfl (le_zeros le_rfl)
  · exact (((Near.of_le rows).act f).trans v).mono le_rfl (le_sup_right.trans (le_zeros le_rfl))
  · exact (((sup D new).mono le_rfl (sup_le le_rfl (le_sup_right.trans (le_zeros' (le_sup_left.trans i'))))).inf
      ((((Near.of_le cols).act f).trans v).mono le_rfl (le_sup_right.trans (le_zeros' (θ := θ) le_rfl)))).mono le_rfl fun _ _ => inf_union.ge
  · exact ((Near.of_le level).act f).trans (.of_eventually ((F.and (R.on_ker N)).mono fun _ h ω => Grid.image_van _ h.2 (h.1 ω).1))

end Grids.Negative
end RankTwoForms.Component
