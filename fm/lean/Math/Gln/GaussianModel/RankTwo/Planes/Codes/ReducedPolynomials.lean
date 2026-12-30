import Gln.GaussianModel.RankTwo.Planes.Codes.AdmissibleFamilies
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Pascal Filter Matrix Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {ι ι' : τ → Type} {T κ μ μ' : Type} {Λ : Submodule FldInt Pt} {α α' : Qbar} {s w s' w' : ℝ} {L : Lin} [World L] {W : AllFields τ L}
  (F : Frame W (area τ)) {V : L.Div}

theorem Depth.op_eq [Finite κ] [Finite μ] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] (d : Depth W V) (A : Space (area τ) ι κ) (B : Space (area τ) ι' μ)
    {a b : ∀ i, Matrix (ι' i) (ι i) Qbar} (h : Entries (W.Integral V) a) (k : Entries (W.Integral V) b)
    (e : ∀ᶠ i in τ.𝒰, ∀ u v, d.Dvd i (a i u v - b i u v)) : (F.mod V).op A B a = (F.mod V).op A B b :=
  F.mod_congr A B d.modulus.toPosDiv h (d.entries ((h.sub k).mono fun _ h => h.adm) e)

variable (τ T μ Λ) in
structure Rows where
  ι : τ → Type
  [fintype : ∀ i, Fintype (ι i)]
  space : Space (area τ) ι μ
  col : μ → T
  pt (i) : ι i → Pt
  mem (i u) : pt i u ∈ Λ
  bounded : ∃ ϱ : ℝ, ∀ᶠ i in τ.𝒰, ∀ u j, ‖(pt i u j : Adele)‖ ≤ ϱ * fldRoot (τ.N i) ^ 2
  inj (i) : Function.Injective fun u => (pt i u, col (space.emb i u).1)

attribute [instance] Rows.fintype

namespace Rows
variable (R : Rows τ T μ Λ) (R' : Rows τ T μ' Λ)

def mat (f : ∀ i, ι i → Pt → Qbar) (i) : Matrix (R.ι i) (ι i) Qbar := .of fun u m => f i m (R.pt i u)

@[simp] theorem mat_apply (f : ∀ i, ι i → Pt → Qbar) (i u m) : R.mat f i u m = f i m (R.pt i u) := rfl

theorem adm {f : ∀ i, ι i → Pt → Qbar} (h : Small Λ f) : Entries Adm (R.mat f) := fun x e =>
  let ⟨ϱ, b⟩ := R.bounded
  h ϱ x ((b.and e).mono fun _ ⟨b, u, m, e⟩ => ⟨m, _, R.mem _ u, b u, e⟩)

theorem integral {f : ∀ i, ι i → Pt → Qbar} (m : Modulus W V) (h : AreInt Λ α s w f) (k : Entries Adm (R.mat f)) : Entries (W.Integral V) (R.mat f) :=
  let ⟨_, _, h⟩ := h
  entries_integral m k (h.mono fun _ h _ v => (h v).int _ (R.mem ..))

theorem entries (m : Modulus W V) (Φ : Family τ Λ α s w) : Entries (W.Integral V) (R.mat Φ.f) := R.integral m Φ.int (R.adm Φ.small)

variable [Finite κ] [Finite μ] [Finite μ']

variable (V) in
def span (Φ : Family τ Λ α s w) : (Red V).Sub μ := ((F.mod V).op Φ.space R.space (R.mat Φ.f)).range

variable (V α s w) in
def low : (Red V).Sub μ := ⨆ Φ : Family τ Λ α s w, R.span F V Φ

theorem directed (m : Modulus W V) : Directed (· ≤ ·) fun Φ : Family τ Λ α s w => R.span F V Φ := fun Φ Ψ => by
  have e : R.span F V (Φ.sum Ψ) = (((F.mod V).op Φ.space R.space (R.mat Φ.f)).copair ((F.mod V).op Ψ.space R.space (R.mat Ψ.f))).range := by
    rw [← Acts.op_fromCols _ _ _ _ (R.entries m Φ) (R.entries m Ψ), span]; congr; ext i u (v | v) <;> rfl
  refine ⟨Φ.sum Ψ, ?_, ?_⟩ <;> simp only [e] <;> intro _ h <;> obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 h
  exacts [Lin.Map.mem_image.2 ⟨Sum.elim x 0, trivial, by simp⟩, Lin.Map.mem_image.2 ⟨Sum.elim 0 x, trivial, by simp⟩]

theorem low_le_sub (m : Modulus W V) : R.low α s w F V ≤ (F.mod V).sub R.space :=
  iSup_le fun Φ => Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 ((F.mod V).op_mem _ _ (R.entries m Φ) _)

theorem image_low (m : Modulus W V) {g : ∀ i, Matrix (R'.ι i) (R.ι i) Qbar} (h : Entries (W.Integral V) g)
    (e : ∀ᶠ i in τ.𝒰, ∀ (f : Pt → Qbar) u, ∑ v, g i u v * f (R.pt i v) = f (R'.pt i u)) :
    ((F.mod V).op R.space R'.space g).image (R.low α s w F V) = R'.low α s w F V := by
  refine (Lin.Map.gc _).l_iSup.trans (iSup_congr fun Φ => ?_)
  rw [span, ← Lin.Map.image_comp, Acts.op_comp _ _ _ _ h (R.entries m Φ), span,
    Acts.op_congr _ _ _ (R'.entries m Φ) (e.mono fun i e => Matrix.ext fun u v => (e (Φ.f i v) u).symm)]
  rfl

variable [Heights]

theorem le_low [∀ i, Fintype (ι i)] (d : Depth W V) (hs : 0 < s) (hw : 0 < w) (A : Space (area τ) ι κ) {a : ∀ i, Matrix (R.ι i) (ι i) Qbar}
    (h : Entries (W.Integral V) a) (K : Subfield Qbar) [NumberField K]
    (e : ∀ᶠ i in τ.𝒰, ∀ m, ∃ f, IsIntOn Λ K α (s * τ.N i) (w * τ.N i) f ∧ ∀ u, d.Dvd i (a i u m - f (R.pt i u))) :
    ((F.mod V).op A R.space a).range ≤ R.low α s w F V := by
  obtain ⟨f, e⟩ := skolem.1 (e.mono fun _ => Classical.skolem.1)
  obtain ⟨g, n, k, c⟩ := d.exists_small (f := f) ⟨K, ‹_›, e.mono fun _ e m => (e m).1⟩ hs hw
  rw [d.op_eq F A _ h (R.integral d.modulus n (R.adm k)) ((e.and c).mono fun _ e u m => ((e.1 m).2 u).trans (e.2 m _))]
  exact le_iSup (R.span F V) (⟨ι, κ, A, g, n, k⟩ : Family τ Λ α s w)

theorem low_le_low (d : Depth W V) (hs : 0 < s') (hw : 0 < w') (K₀ : Subfield Qbar) [NumberField K₀]
    (e : ∀ K, K₀ ≤ K → ∀ᶠ i in τ.𝒰, ∀ f, IsIntOn Λ K α (s * τ.N i) (w * τ.N i) f → ∃ g, IsIntOn Λ K α' (s' * τ.N i) (w' * τ.N i) g ∧ ∀ t ∈ Λ, d.Dvd i (f t - g t)) :
    R.low α s w F V ≤ R.low α' s' w' F V := iSup_le fun Φ =>
  let ⟨K, _, l, _, h⟩ := Φ.int.exists_field K₀
  R.le_low F d hs hw _ (R.entries d.modulus Φ) K (((e K l).and h).mono fun _ e m => (e.1 _ (e.2 m)).imp fun _ h => ⟨h.1, fun _ => h.2 _ (R.mem ..)⟩)

omit [Heights] in
theorem _root_.RankTwoForms.Planes.Codes.leg_pos (h : 0 < s) (i) : 0 < s * τ.N i := mul_pos h (mod_cast τ.N_pos i)

omit [Heights] in
theorem low_mono (hs : 0 < s) (hw : 0 < w) (a : s ≤ s') (b : w ≤ w') : R.low α s w F V ≤ R.low α s' w' F V := iSup_le fun Φ =>
  le_iSup (R.span F V) (⟨Φ.ι, Φ.κ, Φ.space, Φ.f, Φ.int.imp fun _ => .imp fun _ h => h.mono fun i h m =>
    (h m).mono (leg_pos hs i) (leg_pos hw i) (by gcongr) (by gcongr), Φ.small⟩ : Family τ Λ α s' w')

theorem excess_low_le [Basics] [Ample Λ] (m : Modulus W V) (hs : 0 < s) (hw : 0 < w) (a : s ≤ s') (b : w ≤ w') :
    exc (R.low α s' w' F V) (R.low α s w F V) ≤ s' * w' - s * w := by
  obtain ⟨d⟩ := nonempty_depth m
  refine excess_iSup_le₂ (R.directed F m) fun Φ => ?_
  obtain ⟨K, _, y, z, h⟩ := Φ.int.exists_field fldRange
  have a' i : s * τ.N i ≤ s' * τ.N i := by gcongr
  have b' i : w * τ.N i ≤ w' * τ.N i := by gcongr
  choose g k e using fun i => Basics.exists_generators Λ K y z (leg_pos hs i) (leg_pos hw i) (a' i) (b' i)
  obtain ⟨c, e⟩ := skolem.1 (h.mono fun i h => Classical.skolem.1 fun m => e i _ (h m))
  have r : (area τ).Ratio (fun i => Fintype.card (Fin (2 * ((triangle (s' * τ.N i) (w' * τ.N i)).card - (triangle (s * τ.N i) (w * τ.N i)).card)))) (s' * w' - s * w) := by
    convert ((ratio_area (τ := τ) (Basics.tendsto_card (hs.trans_le a) (hw.trans_le b))).sub (ratio_area (Basics.tendsto_card hs hw))).const_mul 2 using 2 with i
    · simp [Nat.cast_sub (Finset.card_le_card (triangle_subset (leg_pos hs i) (leg_pos hw i) (a' i) (b' i)))]; ring
    · ring
  obtain ⟨A⟩ := nonempty_space r
  obtain ⟨g', n, o, eg⟩ := d.exists_small (f := g) ⟨K, ‹_›, .of_forall k⟩ (hs.trans_le a) (hw.trans_le b)
  obtain ⟨c', o', ec⟩ := d.exists_adm K (a := fun i => .of fun j m => c i m j) (e.mono fun _ e j m => (e m).1 j)
  have G := R.integral m n (R.adm o)
  have C := entries_integral m o' (ec.mono fun _ e u v => (e u v).1)
  have l := R.le_low (α := α) F d hs hw Φ.space ((R.entries m Φ).sub (G.mul C A.poly)) K <| by
    filter_upwards [e, eg, ec] with i e eg ec v
    refine ⟨_, (e v).2, fun u => ?_⟩
    simp only [Matrix.sub_apply, mul_apply, mat_apply, Pi.sub_apply, Finset.sum_apply, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ _ (fun _ _ => Depth.Dvd.add) d.dvd_zero fun j _ => ?_
    convert ((ec j v).2.mul ((k i j).mem (R.mem i u)).2).add ((eg j (R.pt i u)).mul (ec j v).1) using 1
    simp; ring
  grw [← l, span, Lin.Map.excess_image_le_rk_sub, Acts.op_sub _ _ _ (R.entries m Φ) (G.mul C A.poly), sub_sub_cancel, ← Acts.op_comp _ _ A _ G C,
    Lin.Map.image_comp, Lin.Map.rk_image_le]
  refine le_trans ?_ ((F.mod V).rk_sub A r).le
  exact rk_mono (Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 ((F.mod V).op_mem _ _ C _))

end Rows
end RankTwoForms.Planes.Codes
