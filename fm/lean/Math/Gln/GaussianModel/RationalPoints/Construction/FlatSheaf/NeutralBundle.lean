import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Heights
import Gln.GaussianModel.RationalPoints.Isotropic.Atlas
import Gln.GaussianModel.RationalPoints.Scalars.ExtensionsAndLimits
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Isotropic
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι κ : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

namespace Stage
variable (W : Stage c U) (x : U)

def ev (X : W.J → L.Sub ι) (j : W.J) : L.Sub ι := (W j).ev x (X j)

def along : Pieces L W.J :=
  ⟨fun j => (W j).ev x (W j).lo, fun j => (W j).ev x (W j).hi, W.weight, fun j => (W j).shift x,
    fun j => (W j).fin_lo.isSubbundlePair_ev_of_le (W j).fin_hi (W j).lo_le_hi x, W.nonneg⟩

theorem along_bot (j) : (W.along x).bot j = (W j).ev x ((W j).bot : L.Sub ι) := (PHom.map_pow _ (W j).fin_lo.moving_of_has).symm
theorem along_top (j) : (W.along x).top j = (W j).ev x ((W j).top : L.Sub ι) := (PHom.map_pow _ (W j).fin_hi.moving_of_has).symm

theorem along_size : (W.along x).size = W.size :=
  W.sum_congr fun j => (PartialRankEmbedding.exc_apply_apply _ (W j).fin_hi.moving_of_has (W j).fin_lo.moving_of_has).trans (GaussianFoundations.excess_of_ge₂ (W j).lo_le_hi)

theorem along_h0 (X Y : W.J → L.Sub ι) (t) : (W.along x).h0 (W.ev x X) (W.ev x Y) t = W.h0 x X Y t := W.sum_congr fun j => ((W j).h0_eq ..).symm
theorem along_h1 (X Y : W.J → L.Sub ι) (t) : (W.along x).h1 (W.ev x X) (W.ev x Y) t = W.h1 x X Y t := W.sum_congr fun j => ((W j).h1_eq ..).symm

theorem along_defect : (W.along x).defect = W.defect x :=
  (congrArg₂ _ (W.along_h0 x (W · |>.lo) (W · |>.hi) 0) (W.along_h1 x (W · |>.lo) (W · |>.hi) 0)).trans (W.sum_add ..).symm

end Stage

namespace Stages
variable {W : Stages c U I} {𝒰 : Ultrafilter I} {X X' : W.Family ι} {x : U} {S : Set Site}

namespace Has
variable (h : W.Has X) (h' : W.Has X') (x : U) (n : I)
include h

theorem on_ev (j) : On W.sites ((W n).ev x (X n) j) := (Vars.lifts _ _).fits.on_ev (h.has n j).moving_of_has (W.subset n j) (h.on n j)

theorem along (l : W.sites ⊆ S) : ((W n).along x).Has (On S) ((W n).ev x (X n)) :=
  ⟨fun j => ((W n).along_bot x j).trans_le (PHom.mono _ (Piece.has_bot _).moving_of_has (h.has n j).moving_of_has (h.has n j).bot_le),
    fun j => (PHom.mono _ (h.has n j).moving_of_has (Piece.has_top _).moving_of_has (h.has n j).le_top).trans ((W n).along_top x j).ge, fun j => On.mono (h.on_ev x n j) l⟩

theorem along_ht : ((W n).along x).ht ((W n).ev x (X n)) = (W n).ht x (X n) := (W n).sum_congr fun j => by
  rw [Stage.along_bot, (h.has n j).ht_eq, Stage.ev, (Piece.has_bot _).rk_ev]; rfl

theorem along_rk : ((W n).along x).exc ((W n).ev x (X n)) ((W n).along x).bot = (W n).rk (X n) := (W n).sum_congr fun j => by
  rw [Stage.along_bot]; exact (PartialRankEmbedding.exc_apply_apply _ (h.has n j).moving_of_has (Piece.has_bot _).moving_of_has).trans (GaussianFoundations.excess_of_ge₂ (h.has n j).bot_le)

include h'

theorem along_dist : ((W n).along x).dist ((W n).ev x (X n)) ((W n).ev x (X' n)) = (W n).dist (X n) (X' n) :=
  (W n).sum_congr fun j => PartialRankEmbedding.dist_eq _ (h.has n j).moving_of_has (h'.has n j).moving_of_has

end Has

theorem Best.bounded (b : W.Best 𝒰 X x) (h : W.Fin X) (s : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1)) : ∃ C, ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ C := by
  obtain ⟨t, b⟩ := b 1 one_pos
  refine ⟨1 + |t| * (Nat.card ι * 2), ?_⟩
  filter_upwards [b, s.eventually_le_const one_lt_two] with n b s
  grw [h.price_height_le_add_stageDegreeExcess W.fin_bot n x |t|, h.price_stageDegreeExcess_antitone n x (le_abs_self t), b, (W n).dist_le (h.has n) (W.has_bot.has n), s, (W n).ht_bot, zero_add]

variable [FiniteDimensional ℝ U]

theorem Neutral.tendsto_defect (h : W.Neutral 𝒰) (x) : Tendsto (fun n => (W n).defect x) 𝒰 (𝓝 0) := by
  obtain ⟨q, p⟩ := Form.exists_posDef U
  refine tendsto_order.2 ⟨fun a l => .of_forall fun n => l.trans_le ((W n).defect_nonneg x), fun a l => ?_⟩
  obtain ⟨t, tp, l⟩ := exists_pos_mul_lt l (q x)
  exact (h.defect (t • q) fun v n => mul_pos tp (p v n)).mono fun n h => (h x).trans_lt (by simpa [mul_comm] using l)

theorem Neutral.along (h : W.Neutral 𝒰) (x) : NeutralLimit 𝒰 fun n => (W n).along x :=
  ⟨by simpa only [Stage.along_size] using h.size, by simpa only [Stage.along_defect] using h.tendsto_defect x⟩

namespace Limit
variable {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (Λ : W.Limit 𝒰 k K) (N : W.Neutral 𝒰) (x : U)

def Bounded (Y : K.Sub ι) : Prop := ∃ X C, Λ.To X Y ∧ W.Fin X ∧ ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ C

theorem bounded_bot : Λ.Bounded x (⊥ : K.Sub ι) := ⟨_, 0, Λ.to_bot, W.fin_bot, .of_forall fun n => ((W n).ht_bot x).le⟩

include N

theorem bounded_top : Λ.Bounded x (⊤ : K.Sub ι) := ⟨_, Nat.card ι * 1, Λ.to_top, W.fin_top,
  ((N.tendsto_defect x).eventually_le_const one_pos).mono fun n l => ((W n).ht_top_le x).trans (by gcongr)⟩

variable {Λ x} in
theorem Bounded.fibre {Y : K.Sub ι} {Y' : K.Sub κ} (h : Λ.Bounded x Y) (h' : Λ.Bounded x Y') (f : Matrix κ ι k) :
    Λ.Bounded x (Y ⊓ Y'.scalarComap f) ∧ Λ.Bounded x (Y.scalarMap₂ f ⊔ Y') := by
  obtain ⟨X, C, t, i, b⟩ := h; obtain ⟨X', C', t', i', b'⟩ := h'
  have p : W.Fin fun n j => X n j ⊓ (X' n j).scalarComap f := ⟨(t.inf_kcomap t' f).has, fun n j v => Class.inf _ (i.fin n j v) (Class.kcomap _ (i'.fin n j v))⟩
  have q : W.Fin fun n j => (X n j).scalarMap₂ f ⊔ X' n j := ⟨(t.limit_scalarMap_sup t' f).has, fun n j v => Class.sup _ (Class.kmap _ (i.fin n j v)) (i'.fin n j v)⟩
  have d (a : ℝ) := ((N.tendsto_defect x).const_mul a).eventually_le_const (u := 1) (by simp)
  refine ⟨⟨_, C + C' + 1, t.inf_kcomap t' f, p, ?_⟩, _, C + C' + 1, t.limit_scalarMap_sup t' f, q, ?_⟩ <;>
    filter_upwards [b, b', d (Nat.card ι), d (Nat.card κ)] with n _ _ _ _ <;> linarith [i.ht_kfibre i' f n x, p.le_ht n x, q.le_ht n x]

def bounded : Class K where
  Mem := Λ.Bounded x
  top := Λ.bounded_top N x
  inf h h' := by classical simpa using (h.fibre N h' 1).1
  map {_ _ _ _ f _} h := by simpa using (h.fibre N (Λ.bounded_bot x) (f.toK k)).2
  comap {_ _ _ _ f _} h := by simpa using ((Λ.bounded_top N x).fibre N h (f.toK k)).1

omit N in
private theorem scalar_eq (K : Lin) [Module k K.M] [Linear k K] (a : k) :
    scalar K a = scalarKer (scalarMatrixOf k fun x (_ : Unit) => x (.inr ()) - a • x (.inl ())) := by ext; simp [funext_iff, sub_eq_zero]

instance : (Λ.bounded N x).HasScalars k := ⟨fun a => by
  rw [scalar_eq, ← top_inf_eq (scalarKer _)]; exact ((Λ.bounded_top N x).fibre N (Λ.bounded_bot x) _).1⟩

omit N in
theorem to_scalar (a : k) : Λ.To (fun n j => scalar L a ⊓ (W n j).top ⊔ (W n j).bot) (scalar K a) := by
  let f := scalarMatrixOf k fun (x : Unit → _) => Sum.elim x (a • x)
  have e {K : Lin} [Module k K.M] [Linear k K] (Q : K.Sub Unit) : Q.scalarMap₂ f = scalar K a ⊓ Q.pow _ := by
    ext y; simp only [f, mem_scalarMap, act_scalarMatrix_of_formula, Lin.Sub.mem_inf, mem_scalar, Lin.Sub.mem_pow]
    refine ⟨?_, fun h => ⟨_, h.2 (.inl ()), funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => h.1.symm⟩)⟩⟩
    rintro ⟨y, m, rfl⟩; exact ⟨rfl, Sum.forall.2 ⟨fun _ => m, fun _ => Q.smul_mem a m⟩⟩
  simpa only [e, pow_top, inf_top_eq] using Λ.to_hi.limit_scalarMap_sup_bot f

variable [Unbounded (𝒰 : Filter I)]

theorem exists_view (sw : c.C.HasSwaps) : ∃ V : View k (Λ.bounded N x),
    (∀ {ι : Type} [Finite ι] {X : W.Family ι} {Y C}, Λ.To X Y → W.Fin X → (∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ C) → ht (V.ev Y) ≤ C) ∧
    (∀ {ι : Type} [Finite ι] {X : W.Family ι} {Y}, Λ.To X Y → W.Fin X → W.Best 𝒰 X x → Tendsto (fun n => (W n).ht x (X n)) 𝒰 (𝓝 (ht (V.ev Y)))) ∧
    ∀ {ι : Type} [Finite ι] {X' X : W.Family ι} {Y' Y}, Λ.To X' Y' → Λ.To X Y → W.Fin X' → W.Fin X → W.Best 𝒰 X' x → W.Best 𝒰 X x → X' ≤ X →
      ∀ t, Tendsto (fun n => (W n).h0 x (X' n) (X n) t) 𝒰 (𝓝 (h0 (V.ev Y') (V.ev Y) t)) := by
  obtain ⟨B, _, ⟨Λ'⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun _ => L) fun _ => one_pos
  obtain ⟨_, _, _⟩ := Λ'.exists_scalars k
  obtain ⟨S, d, s, i⟩ := Set.Infinite.exists_subset_countable_infinite (s := W.sitesᶜ) fun h =>
    Set.not_countable_univ (by simpa using W.countable.union h.countable)
  have on (n) : ((W n).along x).StageInClass (On W.sites) := fun j => ⟨Λ.to_lo.has.on_ev x n j, Λ.to_hi.has.on_ev x n j⟩
  obtain ⟨A, rfl, -, -, F⟩ := (N.along x).exists_atlas on W.countable s i (Set.subset_compl_iff_disjoint_left.1 d) c sw fun n j =>
    ⟨Vars.alg_of_moving ((Vars.lifts _ _).fits.moving_eval (W n j).fin_lo.moving_of_has), Vars.alg_of_moving ((Vars.lifts _ _).fits.moving_eval (W n j).fin_hi.moving_of_has)⟩
  rw [Set.subset_compl_comm] at d
  let R {ι : Type} [Finite ι] (Y : K.Sub ι) (E : B.Sub ι) := ∃ X, Λ.To X Y ∧ A.To Λ' (fun n => (W n).along x) (fun n => (W n).ev x (X n)) E
  have all {ι : Type} [Finite ι] {X : W.Family ι} {Y E} (r : R Y E) (t : Λ.To X Y) : A.To Λ' (fun n => (W n).along x) (fun n => (W n).ev x (X n)) E :=
    let ⟨X', t', a⟩ := r; F.congr a (t.has.along x · d) (by simpa only [t.has.along_dist t'.has] using t.dist_zero t')
  let ev {ι : Type} [Finite ι] (Y : K.Sub ι) := Classical.epsilon (R Y)
  have eq {ι : Type} [Finite ι] {Y : K.Sub ι} {E} (r : R Y E) : ev Y = E := r.elim fun _ t => (all (Classical.epsilon_spec ⟨_, r⟩) t.1).unique t.2
  have lim {ι : Type} [Finite ι] {X : W.Family ι} {Y} (b : Λ.Bounded x Y) (t : Λ.To X Y) :
      A.To Λ' (fun n => (W n).along x) (fun n => (W n).ev x (X n)) (ev Y) := by
    obtain ⟨X', C, t', f, b⟩ := b
    obtain ⟨E, e⟩ := F.exists_to (Λ := Λ') (X := fun n => (W n).ev x (X' n)) (C := C)
      (fun n => have h := t'.has.along x n d; ⟨h.1, h.2, fun j => ⟨h.3 j, (f.piece n j).bundle_stage_eval x⟩⟩) W.countable (t'.has.on_ev x)
      (by simpa only [t'.has.along_ht])
    exact all (Classical.epsilon_spec (p := R Y) ⟨E, X', t', e⟩) t
  have le {ι : Type} [Finite ι] {X : W.Family ι} {Y C} (t : Λ.To X Y) (f : W.Fin X) (b : ∀ᶠ n in 𝒰, (W n).ht x (X n) ≤ C) : Bdl (ev Y) ∧ ht (ev Y) ≤ C :=
    F.ht_le (lim ⟨X, C, t, f, b⟩ t) (fun n j => (f.piece n j).bundle_stage_eval x) (by simpa only [t.has.along_ht]) tendsto_const_nhds
  have best {ι : Type} [Finite ι] {X : W.Family ι} {Y} (t : Λ.To X Y) (f : W.Fin X) (b : W.Best 𝒰 X x) :
      A.Best Λ' (fun n => (W n).along x) (fun n => (W n).ev x (X n)) (ev Y) := by
    obtain ⟨C, l⟩ := b.bounded f N.size
    have a := lim ⟨X, C, t, f, l⟩ t
    have bdl n j := (f.piece n j).bundle_stage_eval x
    refine ⟨a, bdl, tendsto_order.2 ⟨fun _ => F.eventually_lt a bdl, fun u p => ?_⟩⟩
    obtain ⟨E, e⟩ := F.exists_best (C := C) a bdl (by simpa only [t.has.along_ht])
    obtain ⟨r, b⟩ := b _ (half_pos (sub_pos.2 p))
    filter_upwards [b, (e.tendsto_ht.add ((F.tendsto_dist a e.toTo).const_mul r)).eventually_lt_const (u := (u + ht (ev Y)) / 2) (by simp; linarith)] with n _ _
    have : (W n).ht x (X n) ≤ ((W n).along x).ht (E n) + (W n).price x (X n) r + r * ((W n).along x).dist ((W n).ev x (X n)) (E n) := by
      change _ ≤ (W n).sum _ + _ + r * (W n).sum _
      gather_sums; refine (W n).sum_le fun j => ?_
      rw [Stage.along_bot, (Piece.has_bot _).rk_ev]
      exact (f.piece n j).height_le_raw_add_slopeTail_add_dist (e.isBundleEntry₂ n j) (((W n).along_bot x j).ge.trans ((e.has n).1 j)) (((e.has n).2 j).trans ((W n).along_top x j).le) r
    rw [t.has.along_ht]; linarith
  have rep {ι : Type} [Finite ι] (Y : K.Sub ι) := (Λ.exists_to Y).choose_spec
  have mov {ι : Type} [Finite ι] (Y : K.Sub ι) n j := ((rep Y).has.has n j).moving_of_has
  refine ⟨{ B, ev := ⟨⟨ev, fun {_ _ Y Y'} h h' => eq ⟨_, (rep Y).inf (rep Y'), ?_⟩, fun f Y h => eq ⟨_, (rep Y).map f, ?_⟩,
              fun f Y h => eq ⟨_, (rep Y).comap f, ?_⟩⟩, fun {_ _ Y} h => ?_⟩
            bdl := fun ⟨_, _, t, f, b⟩ => (le t f b).1
            ev_scalar a := eq ⟨_, Λ.to_scalar a, ?_⟩ },
    fun t f b => (le t f b).2, fun t f b => (best t f b).tendsto_ht.congr (t.has.along_ht x), fun t' t f' f b' b l w => ?_⟩
  · convert (lim h (rep Y)).inf (lim h' (rep Y')) using 1
    exact funext₂ fun n j => PHom.map_inf _ (mov Y n j) (mov Y' n j)
  · convert F.map (lim h (rep Y)) f using 1
    funext n j; rw [Stage.along_bot, Stage.ev, PHom.map_sup _ (Class.map _ (mov Y n j)) (Piece.has_bot _).moving_of_has, PHom.map_map _ _ (mov Y n j)]; rfl
  · convert F.comap (lim h (rep Y)) f using 1
    funext n j; rw [Stage.along_top, Stage.ev, PHom.map_inf _ (Class.comap _ (mov Y n j)) (Piece.has_top _).moving_of_has, PHom.map_comap _ _ (mov Y n j)]; rfl
  · exact tendsto_nhds_unique ((F.tendsto_rk (lim h (rep Y))).congr ((rep Y).has.along_rk x)) (rep Y).tendsto_rk
  · convert F.outside (Λ'.to_scalar a) fun _ => Class.scalar _ a using 1
    funext n j
    rw [Stage.along_top, Stage.along_bot, Stage.ev, PHom.map_sup _ (Class.inf _ (Class.scalar _ a) (Piece.has_top _).moving_of_has) (Piece.has_bot _).moving_of_has,
      PHom.map_inf _ (Class.scalar _ a) (Piece.has_top _).moving_of_has, Vars.ev_rat (Class.scalar _ a)]
  · exact (F.tendsto_h0 (best t' f' b') (best t f b) (fun n j => PHom.mono _ (f'.has n j).moving_of_has (f.has n j).moving_of_has (l n j)) W.countable
      (t'.has.on_ev x) (t.has.on_ev x) w).congr fun n => (W n).along_h0 ..

end Limit
end Stages
end GaussianFoundations.Points.Construction.Flat
