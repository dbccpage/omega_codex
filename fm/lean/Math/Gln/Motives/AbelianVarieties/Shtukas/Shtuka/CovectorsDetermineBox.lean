import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Gln.Motives.AbelianVarieties.Shtukas.Chart.NakayamaDefs
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter TensorProduct Module

variable {I : Index}

namespace RampLaws
variable [StateTheory] {S : I → System} {φ : Fibre I S} {X X' Q Q' : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (Q' i)]
  {Z : ∀ i, (S i).Flag (X i)} {Y : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X' i)} {c : ℝ}

theorem rk_prod_le {h : ∀ i, X i →+ X' i} (d : ∀ i, X i →+ Q i) (hZ : φ.State Z) (box : φ.Box Y D) (hc : 0 ≤ c)
    (m : φ.Mor Z (fun i => ((c : ℝ) • Y i)) h) (ker : ∀ i x, d i x = 0 → h i x ∈ D i) :
    φ.rk Z (fun i => (d i).prod (h i)) ≤ φ.rk Z d := by
  have := hZ.finite
  have := box.finite
  have hY := box.toState.smul hc
  have s := hZ.oplus hY
  have sh := s.self.add ((hZ.mor_inr hY).comp (m.comp (hZ.mor_fst hY) s hZ hY) s hY s)
  have h1 := hZ.rk_triangle hY (fun i => (d i).prod (h i)) (fun _ => .inr _ _) fun i => QuotientAddGroup.mk' (D i)
  have h2 := sh.rk_le s s fun i => (d i).prodMap (.id (X' i))
  have h3 := (h1.trans (s.rk_mono (.of_forall ?_))).trans h2
  · rw [hZ.rk_prodMap hY, box.toState.rk_smul hc, box.toState.rk_smul hc, box.rk_quot, box.rk_id] at h3
    linarith
  rintro i ⟨x, y⟩ e
  obtain ⟨a, b⟩ : d i x = 0 ∧ y + h i x = 0 := by simpa [AddMonoidHom.mem_ker, -AddMonoidHom.ker_prodMap] using e
  obtain rfl := eq_neg_of_add_eq_zero_left b
  rw [AddMonoidHom.mem_ker]
  simp [a, ker i x a]

end RampLaws

variable {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O) (tr : O →ₗ[R] R)

def Spans (Δ H : I → ℝ) (P : (I → W.Place) → Prop) : Prop :=
  ∃ (e : ℕ) (g : I → Fin (finrank R O) → GalQ), (∀ᶠ i in I.𝒰, (V i).IsFrame e (g i)) ∧
    ∀ j, ∃ μ, (W.Load μ Δ fun i => H i * I.U i ^ 4) ∧
      ∃ᶠ ω in I.nearly μ, (∀ᶠ i in I.𝒰, W.frob (ω i) ∈ (V i).cls e (g i j)) ∧ P ω

variable (M) in
abbrev covector (n : I → ℕ) (ω : I → W.Place) (i : I) : Res R (O ⊗[R] M) (n i) →+ Res R M (n i) :=
  Res.map (n i) (contr M (formAt tr ((V i).ρ (W.frob (ω i)))))

variable {W V tr} {Δ H : I → ℝ}

theorem RampLaws.load_lower {μ : I → Measure W.Place} (h : W.Load μ Δ fun i => H i * I.U i ^ 4) : W.Load μ Δ H := by
  filter_upwards [h] with i ⟨pos, le⟩
  have pos := (pos_iff_pos_of_mul_pos pos).2 (pow_pos (I.U_pos i) 4)
  refine ⟨pos, le_trans (Measure.le_iff'.2 fun A => ?_) le⟩
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact le_mul_of_one_le_right pos.le (one_le_pow₀ (I.one_le i))

theorem Spans.mp {P P' : (I → W.Place) → Prop} (h : Spans W V Δ H P)
    (k : ∀ μ, W.Load μ Δ H → ∀ᶠ ω in I.nearly μ, P ω → P' ω) : Spans W V Δ H P' := by
  obtain ⟨e, g, fr, h⟩ := h
  refine ⟨e, g, fr, fun j => ?_⟩
  obtain ⟨μ, load, h⟩ := h j
  exact ⟨μ, load, h.mp ((k μ (RampLaws.load_lower load)).mono fun _ a b => ⟨b.1, a b.2⟩)⟩

theorem Spans.mono {P P' : (I → W.Place) → Prop} (h : Spans W V Δ H P) (k : ∀ ω, P ω → P' ω) : Spans W V Δ H P' :=
  h.mp fun _ _ => .of_forall k

variable [StateTheory] [HeightAverageLaws] [Nakayama] [Free R M] [Module.Finite R M] {n t : I → ℕ} {c : ℝ}
  {y : ∀ i, W.Flag (Res R M (n i))} {X Q : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)]

theorem Spans.rk_le {Z : ∀ i, W.Flag (X i)} (d : ∀ i, X i →+ Q i) (p : ∀ i, X i →+ Res R (O ⊗[R] M) (n i))
    (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (hc : 0 ≤ c)
    (bij : ∀ i, Set.BijOn (p i) (d i).ker (Res.down R (O ⊗[R] M) (n i) (t i)).ker)
    (hZ : (W.generic I).State Z) (lZ : W.Light Z H)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Light y H)
    (h : Spans W V Δ H fun ω => (W.fibre I ω Δ).Mor Z (fun i => ((c : ℝ) • y i)) fun i => (covector M W V tr n ω i).comp (p i)) :
    (W.generic I).rk Z (fun i => .id (X i)) ≤ (W.generic I).rk Z d := by
  classical
  have := hV.free
  have := hV.finite
  have := hZ.finite
  obtain ⟨e, g, fr, h⟩ := h
  choose μ load h using h
  obtain ⟨e', dual⟩ := hV.toIsTrace.exists_formAt
  refine W.nakayama (e := e' + e) (fun i j => contr M (formAt tr ((V i).ρ (g i j)))) d p μ hn ht (by simp) ?_ bij hZ lZ
    le_rfl load fun j => ?_
  · filter_upwards [fr] with i fr m
    obtain ⟨a, -, ha⟩ := exists_coords fr.span
    choose z hz using fun k => dual (.proj k ∘ₗ a)
    have key (k j) : tr (z k * (V i).ρ (g i j)) = if k = j then (Adic.L R : R) ^ (e' + e) else 0 := by
      have e1 := congrFun (ha (Pi.single j 1)) k
      have e2 := congr($(hz k) ((V i).ρ (g i j)))
      simp [Pi.single_apply] at e1 e2
      rw [hV.comm, e2, e1, pow_add, mul_ite, mul_zero]
    exact ⟨∑ k, z k ⊗ₜ m k, fun j => by simp [key]⟩
  refine (h j).mp (((RampLaws.load_lower (load j)).box hy ly).mono fun ω box ⟨cls, m⟩ => ?_)
  refine ⟨fun i => contr M (formAt tr ((V i).ρ (W.frob (ω i)))), ?_,
    RampLaws.rk_prod_le d ((W.generic_finer _).state hZ) box hc m fun i x hx => ?_⟩
  · filter_upwards [fr, cls] with i fr cls
    obtain ⟨a, ha⟩ := exists_row fr.span cls.2
    refine ⟨a, TensorProduct.ext' fun x m => ?_⟩
    simp [ha, mul_add, add_smul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, mul_smul]
  · have : Res.down R _ (n i) (t i) (p i x) = 0 := (bij i).mapsTo hx
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Res.down_map, this, map_zero]

variable {Z : ∀ i, W.Flag (Res R (O ⊗[R] M) (n i))}

theorem Spans.rk_id_le (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (hc : 0 ≤ c)
    (hZ : (W.generic I).State Z) (lZ : W.Light Z H)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Light y H)
    (h : Spans W V Δ H fun ω => (W.fibre I ω Δ).Mor Z (fun i => ((c : ℝ) • y i)) (covector M W V tr n ω)) :
    (W.generic I).rk Z (fun _ => .id _) ≤ (W.generic I).rk Z fun i => Res.down R (O ⊗[R] M) (n i) (t i) :=
  Spans.rk_le _ (fun _ => .id _) hV hn ht hc (fun _ => Set.bijOn_id _) hZ lZ hy ly h

theorem Spans.mor {Y : ∀ i, W.Flag (X i)} {D : ∀ i, AddSubgroup (X i)} {f : ∀ i, X i →+ Res R (O ⊗[R] M) (n i)}
    (hV : Small V tr) (hn : I.Modulus n) (ht : t ≤ n) (hc : 0 ≤ c) (hY : (W.generic I).Box Y D) (lY : W.Light Y H)
    (hZ : (W.generic I).Box Z fun i => (Res.down R (O ⊗[R] M) (n i) (t i)).ker) (lZ : W.Light Z H)
    (hy : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) (ly : W.Light y H)
    (h : Spans W V Δ H fun ω => (W.fibre I ω Δ).Mor Z (fun i => ((c : ℝ) • y i)) (covector M W V tr n ω) ∧
      (W.fibre I ω Δ).Mor Y (fun i => ((c : ℝ) • y i)) fun i => (covector M W V tr n ω i).comp (f i)) :
    (W.generic I).Mor Y Z f := by
  have := hV.finite
  have := hY.finite
  let γ i : X i × Res R (O ⊗[R] M) (n i) ≃+ X i × Res R (O ⊗[R] M) (n i) :=
    .mk' (shear (f i)) fun a b => Prod.ext rfl (by simp [add_add_add_comm])
  let A i := W.oplus (Y i) (Z i)
  let B i := W.move (γ i).toEquiv (A i)
  let C i := (A i + B i)
  have bA : (W.generic I).Box A _ := hY.oplus hZ
  have sA := bA.toState
  have sB : (W.generic I).State B := sA.move γ
  have sum : (W.generic I).IsSum A B C := Fibre.isSum_self _ A B
  have sC := sA.sum sB sum (sA.tame.tame_add₃ sB.tame)
  have lA : W.Light A H := lY.oplus lZ
  have lB : W.Light B H := lA.move _
  have mid {T : I → Type} [∀ i, AddCommGroup (T i)] {z : ∀ i, W.Flag (T i)} {k} {φ : W.Fibre I} (sum : φ.IsSum A B C)
      (sz : φ.State z) (m : φ.Mor A z k) (m' : φ.Mor A z fun i => (k i).comp (γ i).toAddMonoidHom) :
      φ.Mor C (fun i => ((2 : ℝ) • z i)) k := by
    have := sz.finite
    have sA := (W.generic_finer φ).state sA
    refine m.sum ((m'.comp (sA.move_mor γ) (sA.move γ) sA sz).ext (by simp)) sA sz (sA.move γ) sz sum ?_
    simpa only [flag_add_self_eq_two_smul] using Fibre.isSum_add_of_pair (φ := φ) sz.normed sz.normed (by simp [Fibre.pairing_self])
  let d i := (AddMonoidHom.id (X i)).prodMap (Res.down R (O ⊗[R] M) (n i) (t i))
  refine bA.rigid γ sum (le_trans (Spans.rk_le (Δ := Δ) (c := 2 * c) d (fun _ => .snd _ _) hV hn ht (by positivity) ?_
    sC (lA.light_add₂ lB) hy ly (h.mp fun μ load => ?_)) ?_)
  · exact fun i => ⟨fun x hx => congrArg Prod.snd hx,
      fun x hx x' hx' e => Prod.ext ((congrArg Prod.fst hx).trans (congrArg Prod.fst hx').symm) e,
      fun x hx => ⟨(0, x), Prod.ext rfl hx, rfl⟩⟩
  · filter_upwards [load.pairing sA.tame sB.tame lA lB] with ω e ⟨mZ, mY⟩
    have fin := W.generic_finer (W.fibre I ω Δ)
    have sY := fin.state hY.toState
    have sZ := fin.state hZ.toState
    have sy := fin.state (hy.toState.smul hc)
    have m := mZ.comp (sY.mor_snd sZ) (sY.oplus sZ) sZ sy
    simp only [dil_mul zero_le_two hc]
    exact mid (Fibre.isSum_add_of_pair sA.normed sB.normed (e.trans (Fibre.pairing_of_self ..)).le) sy m
      ((m.add (mY.comp (sY.mor_fst sZ) (sY.oplus sZ) sY sy)).ext fun i x => (map_add (covector M W V tr n ω i) x.2 (f i x.1)).symm)
  have m := hY.toState.mor_fst hZ.toState
  refine (sC.rk_mono (.of_forall fun i x hx => ?_)).trans
    (RampLaws.rk_prod_le _ sC hY zero_le_two (mid sum hY.toState m m) fun i x hx => ((QuotientAddGroup.eq_zero_iff _).1 hx).1)
  exact Prod.ext (congrArg Prod.snd hx) ((QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst hx)).2

end ShtukaTheory.Shtuka
