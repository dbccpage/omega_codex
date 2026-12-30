import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.Basic
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.GenericIntegers
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Gauss Function ValuedField Orbits Cells
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] {κ κ' : Type} [Finite κ] [Finite κ']
  {M : Width τ} {A Y : Frame W (.N τ)} {C : Frame W M} {B : Frame W ((Width.N τ).mul M)} {𝒜 𝒴 : Ordinary F.low F.Integral F.K}
  {ℬ : Ordinary (F.width M) F.Integral F.K} {𝒥 : Ordinary (F.low.mul (F.width M)) F.Integral F.K} {c : F.I → ℤ}

theorem exists_kron (j : Kron Y.toActs C.toActs B.toActs) (y : F.IsLimit (fun _ => Y) 𝒴) (b : F.IsLimit (fun _ => C) ℬ) :
    ∃ 𝒥 : Ordinary (F.low.mul (F.width M)) F.Integral F.K, F.IsLimit (hQ := (F.low.mul (F.width M)).poly) (fun _ => B) 𝒥 ∧ Kron 𝒴.toActs ℬ.toActs 𝒥.toActs := by
  obtain ⟨𝒥, l, -⟩ := F.exists_isLimit (F.low.mul (F.width M)).poly (fun _ => B) fun _ => rfl
  have e (f : F.I → L.Map Unit Unit) : (F.limit.lim fun i => (f i).graph) = F.limit.point (ultralimitMap F.𝒰 f).graph := by rw [← ultralimit_graph]; rfl
  refine ⟨𝒥, l, ⟨fun {u v} p q => Lin.Map.graph_injective ?_⟩⟩
  refine (l.act ((p.kronecker q fun _ _ => RingClosed.mul (P := F.Integral)).submatrix ..)).trans <| .trans (congrArg (F.limit.point ·) ?_) <|
    HasValue.comp (x := F.limit.point.toSpec) ((y.act p).trans (e _)).symm ((b.act q).trans (e _)).symm
  rw [ultralimit_graph, ← ultralimitMap_comp]
  exact congrArg _ <| ultralimitMap_congr <| ((entries_along.1 p).and (entries_along.1 q)).mono fun _ h => j.kronecker h.1.adm h.2.adm

theorem graph_graded [M.Linear] (h : F.IsLimit (hQ := (F.low.mul (F.width M)).poly) (fun _ => B) 𝒥) {T} (t : IsGraded F.Integral T) :
    (graded κ κ' 𝒥.toActs T).graph = F.limit.lim fun i => (graded κ κ' B.toActs fun n => T (i, n)).graph := by
  let 𝒰 : Acts (F.low.mul (F.width M)) F.Integral _ :=
    actsAlong (F.low.mul (F.width M)).poly (R := fun i => W.Integral (W.primes.div (F.p i))) (fun _ _ h => h.adm) fun _ => B.toActs
  have e : graded κ κ' 𝒰 T = ultralimitMap F.𝒰 fun i => graded κ κ' B.toActs fun n => T (i, n) := by
    simp only [graded, Acts.op, Acts.blocks, Lin.Map.matrix, Lin.Map.cotuple, Lin.Map.pi, ultralimitMap_comp, ultralimitMap_ofMat, ultralimitMap_tuple]; rfl
  rw [ValuedLimit.lim, ultralimit_graph, ← e, graded, graded]
  exact (spec_op (φ := F.limit.point.toSpec) (fun e => .trans (by rw [ValuedLimit.lim, ultralimit_graph]; rfl) (h.act e).symm) _ _ t.entries).symm

theorem oper_move {g} (a : F.IsLimit (fun _ => A) 𝒜) (y : F.IsLimit (fun _ => A.move g) 𝒴) {T} (t : IsOper F.Integral T) :
    𝒴.oper κ κ' T = (perm g).onMap (𝒜.oper κ κ' T) := Lin.Map.graph_injective <| by
  rw [← Hom.map_graph, y.oper t, a.oper t]
  exact .trans (by simp [Acts.oper, Frame.op_move]) (F.limit.lim_perm _ g)

theorem kernelAt_move {g} (a : F.IsLimit (fun _ => A) 𝒜) (y : F.IsLimit (fun _ => A.move g) 𝒴) {t} (m : t ∈ integralFunctions₂ F.Integral) (s) :
    kernelAt κ 𝒴.toActs t s = perm g (kernelAt κ 𝒜.toActs t s) := by simp [kernelAt, Acts.rem, oper_move a y (isMonic_at m s).rem]

theorem Fits.along {e} (h : Fits (.N τ) M κ e) (s : ∀ l : F.scale → ℕ, Short l → Short fun i : F.scale => e i.2 (l i)) : Fits F.low (F.width M) κ (e ·.2) :=
  ⟨s, eventually_along.2 (.of_forall fun _ => h.le)⟩

variable (u : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i)
include u

theorem eventually_ne : ∀ᶠ i : F.scale in F.scale.𝒰, (c i.1 : Qbar) ≠ 0 :=
  eventually_along.2 (u.mono fun i h => .of_forall fun _ => Int.cast_ne_zero.2 fun z : c i = 0 => h (z ▸ dvd_zero _))

def uniformiser (y : F.IsLimit (fun _ => Y) 𝒴) : Frames.Uniformiser 𝒴 where
  val := equation F c
  powers := @mem_integers_iff_forall_short_pow.1 (equation_mem F u)
  act_ball {θ} z := by
    have s {a} (h : a ∈ F.integralSequences) := Entries.scalar (ι := fun i => Fin (F.low i)) (mem_integers_iff_forall_short_pow.1 (comp_fst_mem_integers F h) (F.low.short_len θ))
    have i := s (F.inv_mem u)
    have k := (𝒴.res.act_mul i (s (F.int_mem c))).symm.trans <|
      (𝒴.res.act_congr .one ((eventually_ne u).mono fun _ h => by simp [smul_smul, h])).symm.trans 𝒴.res.act_one
    have e := congrArg (·.act (ball 0)) (𝒴.act_mul (s F.gen_mem) i)
    simp only [act_mul, (act_ball_eq_iff (𝒴.red_act i)).2 fun x => ⟨_, DFunLike.congr_fun k x⟩] at e
    simpa [equation, smul_smul, div_eq_inv_mul, mul_pow] using e.trans (y.image_ball_gen z)

end RankTwoForms.Integers.Series.Smooth
