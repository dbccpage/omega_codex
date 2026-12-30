import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.LongVariable
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.MostNumbersGeneric
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField Orbits Points
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) [F.Principal]

def generic : Filter (F.I → ℤ) := countableGenerate (.range fun b : F.I → ℤ => {c | ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i - b i})

instance : CountableInterFilter (generic F) := inferInstanceAs (CountableInterFilter (countableGenerate _))

theorem generic_apart (b : F.I → ℤ) : ∀ᶠ c in generic F, ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i - b i := CountableGenerateSets.basic ⟨b, rfl⟩

theorem generic_unit : ∀ᶠ c in generic F, ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i := by simpa using generic_apart F 0

theorem tendsto_ceil (θ : ℝ) : Tendsto (fun i => (⌈θ * (F.q i : ℕ)⌉ / (F.q i : ℕ) : ℝ)) F.𝒰 (𝓝 θ) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using F.tendsto_q.inv_tendsto_atTop.const_add θ)
    (fun i => (le_div_iff₀ (F.q_pos i)).2 (Int.le_ceil _)) fun i => (div_le_iff₀ (F.q_pos i)).2 ?_
  simpa [add_mul] using (Int.ceil_lt_add_one _).le

theorem angle_eq {s t : ℝ} (a : s ∈ Set.Ioo 0 1) (b : t ∈ Set.Ioo 0 1) (h : ∀ᶠ i in F.𝒰, ((F.q i : ℕ) : ℤ) ∣ ⌈s * (F.q i : ℕ)⌉ - ⌈t * (F.q i : ℕ)⌉) : s = t := by
  refine tendsto_nhds_unique ((tendsto_ceil F s).congr' ?_) (tendsto_ceil F t)
  filter_upwards [h, ((tendsto_ceil F s).sub (tendsto_ceil F t)).abs.eventually_lt_const (u := 1) (by grind)] with i d l
  rw [← sub_div, abs_div, Nat.abs_cast, div_lt_one (F.q_pos i)] at l
  rw [sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd d (mod_cast l))]

instance : (generic F).NeBot := forall_mem_nonempty_iff_neBot.1 fun U m => by
  obtain ⟨S, l, c, h⟩ := mem_countableGenerate_iff.1 m
  have k (V) (m : V ∈ S) : {t ∈ Set.Ioo (0 : ℝ) 1 | (fun i => ⌈t * (F.q i : ℕ)⌉) ∉ V}.Subsingleton := by
    obtain ⟨b, rfl⟩ := l m
    exact fun s x t y => angle_eq F x.1 y.1 <| ((Frequently.eventually x.2).and (Frequently.eventually y.2)).mono fun _ h => by simpa using h.1.sub h.2
  obtain ⟨t, n, i⟩ := ((c.biUnion fun V m => (k V m).countable).dense_compl ℝ).exists_between zero_lt_one
  exact ⟨fun i => ⌈t * (F.q i : ℕ)⌉, h fun V m => by_contra fun x => n (Set.mem_biUnion m ⟨i, x⟩)⟩

variable [Countable F.I]

def equation (c : F.I → ℤ) (i : F.scale) : Qbar := intEmb (F.p i.1).gen / c i.1

theorem comp_fst_mem_integers {a} (h : a ∈ F.integralSequences) : (fun i : F.scale => a i.1) ∈ integralFunctions₂ F.Integral := mem_integers_iff_forall_short_pow.2 fun _ => F.integral_pow h

theorem equation_mem {c : F.I → ℤ} (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) : equation F c ∈ integralFunctions₂ F.Integral :=
  comp_fst_mem_integers F (mul_mem F.gen_mem (F.inv_mem h))

variable {F} {P : F.Polys}

theorem Letter.exists_joint (Λ : Letter P.frame) : ∃ J : Joint (F.low.mul F.low) P.low,
    F.IsLimit (hQ := (F.low.mul F.low).poly) (fun _ => Λ.long) J.long ∧ F.IsLimit (hQ := (F.low.mul (F.low.mul F.low)).poly) (fun _ => Λ.both) J.both := by
  obtain ⟨ℬ, b, x⟩ := F.exists_isLimit (F.low.mul F.low).poly (fun _ => Λ.long) fun _ => rfl
  obtain ⟨𝒥, j, y⟩ := F.exists_isLimit (F.low.mul (F.low.mul F.low)).poly (fun _ => Λ.both) fun _ => rfl
  have e (f : F.I → L.Map Unit Unit) : (F.limit.lim fun i => (f i).graph) = F.limit.point (ultralimitMap F.𝒰 f).graph := by rw [← ultralimit_graph]; rfl
  refine ⟨⟨ℬ, 𝒥, ⟨(F.low.ratio_const 1).congr (by simp), fun {u v} p q => Lin.Map.graph_injective ?_⟩,
    Λ.disjoint.mono P.sites_frame.ge x.le, y.trans (Λ.sites_both.trans (congrArg₂ _ P.sites_frame x.symm))⟩, b, j⟩
  refine (j.act ((p.kronecker q fun _ _ => RingClosed.mul (P := F.Integral)).submatrix ..)).trans <| .trans (congrArg (F.limit.point ·) ?_) <|
    HasValue.comp (x := F.limit.point.toSpec) ((P.low_act p).trans (e _)).symm ((b.act q).trans (e _)).symm
  rw [ultralimit_graph, ← ultralimitMap_comp]
  exact congrArg _ <| ultralimitMap_congr <| ((entries_along.1 p).and (entries_along.1 q)).mono fun _ h => Λ.joint.kronecker h.1.adm h.2.adm

theorem isUniformiser {Q : Width τ} {hQ} {B : Frame W Q} {ℬ} (h : F.IsLimit (hQ := hQ) (fun _ => B) ℬ) : IsUniformiser F.low ℬ fun i => intEmb (F.p i.1).gen :=
  ⟨fun _ => F.integral_gen_pow, fun z => by simpa only [weight, ← Matrix.smul_one_eq_diagonal] using! h.image_ball_gen z⟩

theorem Joint.generic_inv {Q} (J : Joint Q P.low) (f : J.both.sites.Finite) {E} (e : IsPart E) :
    ∀ᶠ c in generic F, J.Generic E (fun i => intEmb (F.p i.1).gen) fun i => (c i.1 : Qbar)⁻¹ := by
  classical
  let u (c : F.I → ℤ) := if ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i then c else 1
  have k (c) : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ u c i := by unfold u; split; exacts [‹_›, F.eventually_not_dvd one_ne_zero]
  have eq : ∀ᶠ c in generic F, u c = c := (generic_unit F).mono fun _ h => ite_eq_left h
  refine ((J.eventually_generic (l := generic F) (fun c => comp_fst_mem_integers F (F.inv_mem (k c))) (fun b => ?_) f e (comp_fst_mem_integers F F.gen_mem)).and eq).mono
    fun c h => h.2 ▸ h.1
  filter_upwards [eq, generic_apart F (u b)] with c e d
  refine ⟨_, comp_fst_mem_integers F (mul_mem (F.int_mem (u b * c)) (F.inv_mem d)), eventually_along.2 ?_⟩
  filter_upwards [d, k b, k c] with i x y z
  have n {m : ℤ} (h : ¬((F.q i : ℕ) : ℤ) ∣ m) : (m : Qbar) ≠ 0 := Int.cast_ne_zero.2 fun z => h (z ▸ dvd_zero _)
  have x := n x; have y := n y; have z := n z
  refine .of_forall fun _ => ?_
  simp only [e, Pi.mul_apply, Int.cast_mul, Int.cast_sub] at x z ⊢; field_simp

end RankTwoForms.Integers.Gauss
