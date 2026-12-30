import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.ForestModule
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.OperatorSections

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Function Finset Minors
open SteinbergRankThree (AdicField Bop)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E I ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  [DecidableEq ι] {R : Roots K V}

abbrev framesAt (A : R.At) (g : V → 𝔾) (v : V) : Frame K 𝔾 Lam.Point := (A.frame v).translate (g v)

abbrev widthsAt (A : R.At) : V → Width := Lam.rate • A.w

theorem widthsAt_pos (A : R.At) (v) : (widthsAt A v).Pos := (A.pos v).smul Lam.rate_pos

theorem scalarSections_widthsAt (A : R.At) : coxTopSubspace R (widthsAt A) = R.pi.sections A.cocycle := by
  rw [scalarSections_eq_sec_of_nonneg fun v => (widthsAt_pos A v).le, inv_smul_smul₀ Lam.rate_pos.ne']; rfl

theorem HasWidth.maps_at {A B : R.At} {v} {f : functions σ V} (h : HasWidth v f.1) (e : widthsAt B = widthsAt A + v) : A.Maps B f.1 :=
  ⟨f.2, by simpa only [← e, bundle, inv_smul_smul₀ Lam.rate_pos.ne'] using h.maps (w := widthsAt A) fun v => (widthsAt_pos A v).le⟩

theorem into_sub (A : R.At) (J) : into (A.source.sub J) = fullHull ((coxTopSubspace R (widthsAt A) ⊓ J).map (toMap ∘ₗ A.source.code)) := by
  rw [← A.source.sub_sections_inf, A.source.sub_of_le inf_le_left, into_opSpan, Submodule.map_comp, scalarSections_widthsAt]

theorem code_mem_into {A : R.At} {J : R.pi.Sub} {s} (f : SteinbergRankThree.Lam.Full J) (m : s ∈ coxTopSubspace R (widthsAt A)) : toMap (A.source.code s) ∈ into (A.source.sub J) ↔ s ∈ J :=
  mem_into.trans (A.source.mem_iff f ((scalarSections_widthsAt A).le m)).symm

theorem code_mem_space {A : R.At} {s} (m : s ∈ coxTopSubspace R (widthsAt A)) : toMap (A.source.code s) ∈ into A.source.space :=
  A.source.sub_top ▸ (code_mem_into .top m).2 trivial

def ActsAs (A B : R.At) (f : functions σ V) (X : K.Map Unit Unit) : Prop :=
  ∀ s ∈ coxTopSubspace R (widthsAt A), (cox R).act f s ∈ coxTopSubspace R (widthsAt B) ∧ toMap (B.source.code ((cox R).act f s)) = X * toMap (A.source.code s)

theorem exists_op (e : ι ↪ V) {f v} (m : f ∈ within σ e) (d : HasWidth v f.1) {A B : R.At} (eq : ∀ a, widthsAt B (e a) = widthsAt A (e a) + v (e a)) :
    ∃ X, (On (⋃ a, R.sites (e a))).HasMap X ∧ ∀ A' B' : R.At, widthsAt B' = widthsAt A' + v → (∀ v ∉ Set.range e, A'.framings v = B'.framings v) →
      (∀ a, A'.framings (e a) = A.framings (e a) ∧ B'.framings (e a) = B.framings (e a)) → ActsAs A' B' f X := by
  obtain ⟨a, p⟩ := m
  have k : (A.comap e).Maps (B.comap e) a.1 := (HasWidth.comap (p ▸ d)).maps_at (funext eq)
  refine ⟨Bop.val ((A.comap e).op (B.comap e) a.1), Roots.At.on_op (R := R.comap e) k.1, fun A' B' w out same s m => ⟨w ▸ cox_acts_scalarSections d m, ?_⟩⟩
  obtain ⟨k, o⟩ := Stars.op_eq (A := A'.comap e) (B := B'.comap e) (A' := A.comap e) (B' := B.comap e) (same · |>.1) (same · |>.2) k
  rw [scalarSections_widthsAt] at m
  change Bop.val (B'.source.code (R.pi.times f.1 s)) = _ * Bop.val _
  rw [Roots.At.code_times m, p, k.op_comap out, mul_assoc, A'.source.proj_mul_code m, o, map_mul]

namespace ActsAs

variable {A B : R.At} {f : functions σ V} {X : K.Map Unit Unit} (h : ActsAs A B f X)
include h

theorem image_le {J} (l : ∀ s ∈ coxTopSubspace R (widthsAt A), (cox R).act f s ∈ J) : X.image A.source.space ≤ B.source.sub J := by
  have m := (scalarSections_widthsAt A).ge A.source.sec_mem
  refine (Lin.Map.image_comp ..).ge.trans (mem_into.1 ?_)
  exact into_sub B J ▸ le_hull _ ⟨_, ⟨(h _ m).1, l _ m⟩, (h _ m).2⟩

theorem ker_le (inj : ∀ s ∈ coxTopSubspace R (widthsAt A), (cox R).act f s = 0 → s = 0) : A.source.space ⊓ X.ker ≤ ⊥ := le_of_ranges fun a l => by
  have e := (into_sub A ⊤).le (mem_into.2 (l.trans (inf_le_of_left_le A.source.sub_top.ge)))
  refine mem_into.1 ((full_into _).mem ((mem_hull.1 e).mono fun c ⟨s, m, e⟩ => ?_))
  obtain rfl := inj s m.1 <| (code_mem_into (SteinbergRankThree.Lam.Full.ker (J := R.pi.toJets) .id) (h s m.1).1).1 fun v => by
    rw [(h s m.1).2, show toMap _ = _ from e]; simpa [smul_map] using (mem_into.2 l (Bop.val c v)).2
  simp [← e]

end ActsAs

variable [LinearOrder I] [Fintype I] {A : Finset I → R.At} {x : I → ℕ → functions σ V} {X : I → ℕ → K.Map Unit Unit} {J J' : Finset I → R.pi.Sub}
  (h : ∀ s c, ∀ i ∉ s, ActsAs (A s) (A (insert i s)) (x i c) (X i c))
include h

omit [Fintype I] in
theorem Stable.into (a : Stable (fun i c => (cox R).act (x i c)) fun s => coxTopSubspace R (widthsAt (A s)) ⊓ J s) (k : ∀ i c j d, i ≠ j → Commute (X i c) (X j d)) :
    Stable (fun i c => after (X i c)) fun s => into ((A s).source.sub (J s)) := by
  simp only [into_sub]
  refine .hull ⟨fun i c j d n => LinearMap.ext fun f => (k i c j d n).left_comm f, ?_⟩
  rintro s i _ c n ⟨v, m, rfl⟩
  exact ⟨_, a.mem c n m, (h s c i n v m.1).2⟩

theorem multiCubeCohomologyDim_into (a : Stable (fun i c => (cox R).act (x i c)) fun s => coxTopSubspace R (widthsAt (A s)) ⊓ J s)
    (b : Stable (fun i c => (cox R).act (x i c)) fun s => coxTopSubspace R (widthsAt (A s)) ⊓ J' s) (f : ∀ s, SteinbergRankThree.Lam.Full (J' s))
    (k : ∀ i c j d, i ≠ j → Commute (X i c) (X j d)) (ρ n) :
    multiCubeCohomologyDim ρ (fun i c => after (X i c)) (fun s => into ((A s).source.sub (J s))) (fun s => into ((A s).source.sub (J' s))) n =
      multiCubeCohomologyDim ρ (fun i c => (cox R).act (x i c)) (fun s => coxTopSubspace R (widthsAt (A s)) ⊓ J s) (fun s => coxTopSubspace R (widthsAt (A s)) ⊓ J' s) n :=
  multiCubeCohomologyDim_of_almost (f := fun s => toMap ∘ₗ (A s).source.code) a b (a.into h k) (b.into h k) (fun s => ⟨fun v m => ⟨(into_sub ..).ge (le_hull _ ⟨v, m, rfl⟩),
    (code_mem_into (f s) m.1).trans (and_iff_right m.1).symm⟩, (into_sub ..).trans_le (hull_mono le_sup_right)⟩)
    (fun s c i n v m => by rw [sub_eq_zero.2 (by exact (h s c i n v m.1).2.symm)]; exact zero_mem _) n

end SteinbergForms.Scalar
