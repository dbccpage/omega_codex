import Gln.GaussianModel.RationalPoints.Isotropic.Atlas
import Gln.GaussianModel.RationalPoints.Isotropic.UltrafilterField
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Construction Construction.Flat
variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [Finite ι]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] (W : Stages c U I) (𝒰 : Ultrafilter I)

structure Lists where
  probe : I → U
  lim : U
  tendsto (f : U →ₗ[ℝ] ℝ) : Tendsto (fun n => f (probe n)) 𝒰 (𝓝 (f lim))
  D (n : I) : (W n).J → Axis c → Z → ℝ
  lifts (n j) : (W n j).vars.Lifts ((W n j).probe (probe n)) (D n j)

variable [c.spectrum.Growth]

namespace Lists
variable {W 𝒰} (l : Lists W 𝒰) {X : W.Family ι}

abbrev ev (n j) := (W n j).vars.ev (l.D n j)

@[simps] def pieces (n) : Pieces L (W n).J := ⟨fun j => l.ev n j (W n j).lo, fun j => l.ev n j (W n j).hi, (W n).weight,
  fun j => (W n j).vars.ν (l.D n j) - (W n j).form (l.probe n), fun j => (l.lifts n j).isFiniteDegreeSubquotient_eval ((W n j).subq _), (W n).nonneg⟩

theorem bot_eq (n j) : (l.pieces n).bot j = l.ev n j ((W n j).bot : L.Sub ι) := (PHom.map_pow _ (Vars.moving_of_subsheaf (W n j).sh_lo)).symm
theorem top_eq (n j) : (l.pieces n).top j = l.ev n j ((W n j).top : L.Sub ι) := (PHom.map_pow _ (Vars.moving_of_subsheaf (W n j).sh_hi)).symm

theorem ev_sup_bot {n j} {X : L.Sub ι} (m : (W n j).vars.Mov X) : l.ev n j (X ⊔ (W n j).bot) = l.ev n j X ⊔ (l.pieces n).bot j := by
  rw [PHom.map_sup _ m (Piece.has_bot _).moving_of_has, bot_eq]

theorem ev_inf_top {n j} {X : L.Sub ι} (m : (W n j).vars.Mov X) : l.ev n j (X ⊓ (W n j).top) = l.ev n j X ⊓ (l.pieces n).top j := by
  rw [PHom.map_inf _ m (Piece.has_top _).moving_of_has, top_eq]

theorem ev_induced {n j} {X : L.Sub ι} (m : (W n j).vars.Mov X) :
    l.ev n j (X ⊓ (W n j).top ⊔ (W n j).bot) = l.ev n j X ⊓ (l.pieces n).top j ⊔ (l.pieces n).bot j := by
  rw [l.ev_sup_bot (Class.inf _ m (Piece.has_top _).moving_of_has), l.ev_inf_top m]

theorem alg (h : W.Has X) (n j) : c.Alg (l.ev n j (X n j)) := (l.lifts n j).fits.alg_ev (h.1 n j).moving_of_has
theorem on (h : W.Has X) (n j) : On W.sites (l.ev n j (X n j)) := (l.lifts n j).fits.on_ev (h.1 n j).moving_of_has (W.subset n j) (h.2 n j)

theorem in_alg (n) : (l.pieces n).StageInClass c.Alg := fun j => ⟨by simpa using l.alg (ι := Unit) W.has_bot n j, by simpa using l.alg (ι := Unit) W.has_top n j⟩
theorem in_on (n) : (l.pieces n).StageInClass (On W.sites) := fun j => ⟨by simpa using l.on (ι := Unit) W.has_bot n j, by simpa using l.on (ι := Unit) W.has_top n j⟩

theorem ht_eq (h : W.Fin X) (n j) : (W n j).ht (l.probe n) (X n j) = ht (l.ev n j (X n j)) - ht ((l.pieces n).bot j : L.Sub ι) -
    (l.pieces n).shift j * (rk (l.ev n j (X n j)) - rk ((l.pieces n).bot j : L.Sub ι)) := by
  have b := (W n j).fin_bot (ι := ι)
  rw [Piece.ht, (l.lifts n j).deg_eq (h.2 n j _) (h.1.1 n j).le_ambient_pow, (l.lifts n j).deg_eq (b.2 _) b.le_ambient_pow, bot_eq, PartialRankEmbedding.rk_eq _ b.moving_of_has,
    PartialRankEmbedding.rk_eq _ (h.1.1 n j).moving_of_has, Piece.rk, pieces_shift]; ring

theorem tendsto_form [FiniteDimensional ℝ U] {g : I → Form U} {q : Form U} (h : ∀ x, Tendsto (g · x) 𝒰 (𝓝 (q x))) :
    Tendsto (fun n => g n (l.probe n)) 𝒰 (𝓝 (q l.lim)) := by
  let b := Module.finBasis ℝ U
  have e (g : Form U) x : g x = ∑ i, b.coord i x * ∑ j, b.coord j x * g.bil (b j) (b i) := by
    conv_lhs => rw [← g.bil_self, ← b.sum_repr x]
    simp [-Module.Basis.sum_repr, -Form.bil_self]
  simp only [e _ (l.probe _), e _ l.lim, Form.bil_eq]
  exact tendsto_finsetSum _ fun i _ => (l.tendsto _).mul (tendsto_finsetSum _ fun j _ => (l.tendsto _).mul ((((h _).sub (h _)).sub (h _)).div_const _))

end Lists

theorem imp_exists {α : Type} [Nonempty α] {p : Prop} {q : α → Prop} (h : p → ∃ a, q a) : ∃ a, p → q a := ⟨Classical.epsilon q, fun x => Classical.epsilon_spec (h x)⟩

structure Eval extends Lists W 𝒰 where
  atlas : Atlas L fun n => (W n).J
  fits : atlas.Fits 𝒰 c.Alg toLists.pieces
  mem : atlas.AtlasInClasses c.C.toClass c.Alg
  off : Disjoint atlas.aux W.sites

variable {W 𝒰} {k : Type} [Field k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K}

variable (F) in
def finite : Class K := ⟨fun Y => ∀ x, F.Fin x Y, fun _ => Class.top _, fun h k x => Class.inf _ (h x) (k x), fun h x => Class.map _ (h x), fun h x => Class.comap _ (h x)⟩

instance : (finite F).HasScalars k := ⟨fun a x => F.fin_scalar x a⟩

namespace Eval
variable [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [FiniteDimensional ℝ U] (e : Eval W 𝒰) (Λ : CopyLimit 𝒰 L L') {Γ : W.Limit 𝒰 k K}
  (G : Γ.Gives F) {X : W.Family ι} {Y : K.Sub ι}

theorem has (h : W.Has X) (n) : (e.pieces n).Has (On e.atlas.auxᶜ) fun j => e.ev n j (X n j) :=
  ⟨fun j => (e.bot_eq n j).trans_le (PHom.mono _ (W n j).has_bot.moving_of_has (h.1 n j).moving_of_has (h.1 n j).2),
    fun j => (PHom.mono _ (h.1 n j).moving_of_has (W n j).has_top.moving_of_has (h.1 n j).3).trans (e.top_eq n j).ge, fun j => On.compl (e.on h n j) e.off⟩

theorem tendsto_rk (t : Γ.To X Y) : Tendsto (fun n => (e.pieces n).exc (fun j => e.ev n j (X n j)) (e.pieces n).bot) 𝒰 (𝓝 (rk Y)) :=
  t.tendsto_rk.congr fun n => Stage.sum_congr _ fun j => by
    rw [e.bot_eq, PartialRankEmbedding.exc_apply_apply _ (t.has.1 n j).moving_of_has (W n j).has_bot.moving_of_has, excess_of_ge₂ (t.has.1 n j).2]; rfl

include G in
theorem exists_to (y : finite F Y) : ∃ Y', (Bdl Y' ∧ ht Y' ≤ F.ht e.lim Y) ∧ ∀ {X}, Γ.To X Y → e.atlas.To Λ e.pieces (fun n j => e.ev n j (X n j)) Y' := by
  obtain ⟨X, t, f, b⟩ := G.exists_best Y
  let g n := ∑ j, (W n).weight j • let P := W n j; P.vars.form P.probe (P.bot : L.Sub ι) - P.vars.form P.probe (X n j) + P.rk (X n j) • P.form
  have q n x : g n x = (W n).ht x (X n) := (Form.sum_apply ..).trans <| Stage.sum_congr (W n) fun j => by
    simp only [Form.add_apply, Form.sub_apply, Form.smul_apply, Vars.form_apply (f.2 n j) (f.1.1 n j).le_ambient_pow,
      Vars.form_apply ((W n j).fin_bot (ι := ι)).fin (W n j).has_bot.le_ambient_pow, Piece.ht, mul_comm]
  have l := e.tendsto_form (g := g) (q := F.form Y) fun x => by simpa only [q, F.form_eq (y x)] using G.tendsto_ht t f (b.best (y x))
  replace q n : (e.pieces n).ht (fun j => e.ev n j (X n j)) = g n (e.probe n) := ((q ..).trans (Stage.sum_congr _ (e.ht_eq f n))).symm
  have b n j := ((e.lifts n j).fin_iff (f.1.1 n j).1 (f.1.1 n j).le_ambient_pow).1 (f.2 n j _)
  obtain ⟨Y', u⟩ := e.fits.exists_to (Λ := Λ) (fun n => have h := e.has f.1 n; ⟨h.1, h.2, fun j => ⟨h.3 j, b n j⟩⟩) W.countable (e.on f.1)
    ((l.eventually_le_const (lt_add_one _)).mono fun n => (q n).trans_le)
  refine ⟨Y', e.fits.ht_le u b (.of_forall fun n => (q n).le) (F.form_eq (y e.lim) ▸ l), fun s => e.fits.congr u (e.has s.has) ?_⟩
  exact (s.dist_zero t).congr fun n => Stage.sum_congr _ fun j => (PartialRankEmbedding.dist_eq _ (s.has.1 n j).moving_of_has (t.has.1 n j).moving_of_has).symm

include G in
theorem exists_emb : ∃ φ : PartialRankEmbedding (finite F) L', ∀ {ι : Type} [Finite ι] {Y : K.Sub ι}, finite F Y → (Bdl (φ Y) ∧ ht (φ Y) ≤ F.ht e.lim Y) ∧
    ∀ {X}, Γ.To X Y → e.atlas.To Λ e.pieces (fun n j => e.ev n j (X n j)) (φ Y) := by
  choose φ h using fun (ι : Type) [Finite ι] (Y : K.Sub ι) => imp_exists (e.exists_to Λ G (Y := Y))
  have s ι (_ : Finite ι) Y y := @(h ι Y y).2
  refine ⟨⟨⟨fun Y => φ _ Y, fun {_ _ Y Y'} y y' => ?_, fun f Y y => ?_, fun f Y y => ?_⟩, fun {_ _ Y} y => ?_⟩, h _ _⟩ <;>
    obtain ⟨X, t⟩ := Γ.exists_to Y <;> have u := s _ _ _ y t <;> have m n j := (t.has.1 n j).moving_of_has
  · obtain ⟨X', t'⟩ := Γ.exists_to Y'
    exact (s _ _ _ (Class.inf _ y y') (t.inf t')).unique (by simp only [fun n j => (e.ev n j).map_inf (m n j) (t'.has.1 n j).moving_of_has]; exact u.inf (s _ _ _ y' t'))
  · exact (s _ _ _ (Class.map _ y) (t.map f)).unique
      (by simpa only [fun n j => e.ev_sup_bot (Class.map _ (f := f) (m n j)), PHom.map_map, m] using e.fits.map u f)
  · exact (s _ _ _ (Class.comap _ y) (t.comap f)).unique
      (by simpa only [fun n j => e.ev_inf_top (Class.comap _ (f := f) (m n j)), PHom.map_comap, m] using e.fits.comap u f)
  · exact tendsto_nhds_unique (e.fits.tendsto_rk u) (e.tendsto_rk t)

def emb : PartialRankEmbedding (finite F) L' := (e.exists_emb Λ G).choose

variable (y : finite F Y)
include y

theorem to_emb (t : Γ.To X Y) : e.atlas.To Λ e.pieces (fun n j => e.ev n j (X n j)) (e.emb Λ G Y) := ((e.exists_emb Λ G).choose_spec y).2 t
theorem ht_le : ht (e.emb Λ G Y) ≤ F.ht e.lim Y := ((e.exists_emb Λ G).choose_spec y).1.2

theorem rational : Λ.K c (e.emb Λ G Y) := let ⟨_, t⟩ := Γ.exists_to Y
  ⟨(e.to_emb Λ G y t).mem (fun n => (e.mem n).mono (fun _ _ _ => c.alg_of_const) le_rfl) (e.alg t.has), ((e.exists_emb Λ G).choose_spec y).1.1⟩

theorem on_emb {S} (a : e.atlas.sites ⊆ S) (w : W.sites ⊆ S) : On S (e.emb Λ G Y) :=
  let ⟨_, t⟩ := Γ.exists_to Y; (e.to_emb Λ G y t).on a fun n j => On.mono (e.on t.has n j) w

theorem ht_emb [Unbounded (𝒰 : Filter I)] (p : ∀ n, e.probe n = e.lim) : ht (e.emb Λ G Y) = F.ht e.lim Y := by
  obtain ⟨X, t, f, best⟩ := G.exists_best_at (y e.lim)
  have q n : (W n).ht e.lim (X n) = (e.pieces n).ht fun j => e.ev n j (X n j) := p n ▸ Stage.sum_congr _ (e.ht_eq f n)
  have l := G.tendsto_ht t f best; have u := e.to_emb Λ G y t
  have s n j := ((W n j).fin_bot.isSubbundlePair_of_fin (f.piece n j) (f.1.1 n j).2 (e.probe n)); have s' n j := (f.piece n j).isSubbundlePair_of_fin (W n j).fin_top (f.1.1 n j).3 (e.probe n)
  obtain ⟨V, v⟩ := e.fits.exists_best u (fun n j => ((e.lifts n j).isFiniteDegreeSubquotient_eval (s n j)).2) ((l.congr q).eventually_le_const (lt_add_one _))
  refine (e.ht_le Λ G y).antisymm (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨b, price⟩ := best ε pos
  refine le_of_tendsto_of_tendsto l (by simpa using (v.tendsto_ht.add ((e.fits.tendsto_dist u v.toTo).const_mul b)).add_const ε) (price.mono fun n r => ?_)
  dsimp only
  grw [← r, ← p n]
  simp only [Stage.price, Stage.ht, Stage.sum, Pieces.ht, Pieces.dist, Lists.pieces_weight, Finset.mul_sum, mul_left_comm b, ← Finset.sum_add_distrib, ← mul_add]
  refine (e.pieces n).sum_le fun j => ?_
  have a := (e.lifts n j).isFiniteDegreeSubquotient_eval (s n j); have a' := (e.lifts n j).isFiniteDegreeSubquotient_eval (s' n j)
  rw [e.ht_eq f, Piece.price, Piece.h0, Piece.h1, (e.lifts n j).h0_eq (s' n j), (e.lifts n j).h1_eq (s n j), dist_eq_rk, Lists.pieces_shift]
  grw [← le_h0 a' (Bdl.sup a.2 (v.isBundleEntry₂ n j)) le_sup_left (sup_le a'.3 (e.top_eq (ι := ι) n j ▸ (v.has n).2 j)),
    ← le_h1 a (Bdl.inf a.2 (v.isBundleEntry₂ n j)) (le_inf a.3 (e.bot_eq (ι := ι) n j ▸ (v.has n).1 j)) inf_le_left]
  linear_combination ht_sup_add_inf a.2 (v.isBundleEntry₂ n j) - ((W n j).vars.ν (e.D n j) - (W n j).form (e.probe n)) * rk_sup_add_inf (e.ev n j (X n j)) (V n j)

instance [Module k L'.M] [Scalars k L'] [Λ.KeepsScalars k] : (e.emb Λ G).KeepsScalars k := ⟨fun a => ⟨Class.scalar _ a,
  (e.to_emb Λ G (Class.scalar _ a) (Γ.to_scalar a)).unique (by
    simpa only [fun n j => e.ev_induced ((W n j).vars.Mov.scalar a), fun n j => Vars.ev_rat (x := e.D n j) ((W n j).vars.Rat.scalar a)]
      using e.fits.outside (Λ.to_scalar a) fun _ => Class.scalar _ a)⟩⟩

end Eval
end GaussianFoundations.Points.Isotropic
