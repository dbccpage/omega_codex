import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit
import Gln.Reciprocity.FontaineMazur.Extension.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {l : Filter ℝ} {Q : Set ℕ}
  {ε : ℝ} {A : ℝ → G.Sub} {ι : Type} {c : Scales ι} {D : c.DepthLimit (fun _ => Λ) Λ'} (L : c.GroundLimit D (fun _ => G) G')

def far (A : ℝ → G.Sub) (u : ℝ) : G'.Sub := L.limSub fun i => A (u + log (c.factor i))

variable (c) in
theorem tendsto_far_frequency [h : c.IsFar] (u : ℝ) : Tendsto (fun i => u + log (c.factor i)) c.filter atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp h.tendsto)

theorem exp_far_frequency (u : ℝ) (i : ι) : exp (u + log (c.factor i)) = exp u * c.factor i := by
  rw [exp_add, exp_log (c.factor_pos i)]

theorem Algebraic.subLim_far [c.IsFar] (h : Algebraic P atTop 𝓠 A) (u : ℝ) :
    L.SubLim (fun i => A (u + log (c.factor i))) (far L A u) := by
  refine Scales.BundleLimit.HasLim.subLim (.of_approx_degGE fun ε pos => ?_)
  obtain ⟨θ, -, h⟩ := tame_iff.1 h.tame ε pos
  refine ⟨-(exp u / θ), ((tendsto_far_frequency c u).eventually h).mono fun i h => h.height.imp fun T h => ?_⟩
  exact ⟨⟨h.2.1, le_of_eq_of_le (by rw [exp_far_frequency]; ring) h.2.2⟩, (dist_comm ..).trans_le h.1⟩

theorem Invariant.of_subLim [c.IsFar] {A' : ℝ → G'.Sub} (h : Invariant P atTop Q ε A)
    (lim : ∀ u, L.SubLim (fun i => A (u + log (c.factor i))) (A' u)) : Invariant (P.map D.hom) ⊤ Q ε A' := by
  refine h.imp fun θ h => ⟨h.1, .of_forall fun u => ?_⟩
  have k := (tendsto_far_frequency c u).eventually h.2
  refine ⟨fun v hv => le_of_tendsto ((lim u).tendsto_dist (lim v)) (k.mono fun i k =>
    k.dist_le _ ⟨by linarith [hv.1], by linarith [hv.2]⟩), ?_, fun p mem large => ?_⟩
  · obtain ⟨T, hT⟩ := (k.mono fun _ k => k.height).choice
    obtain ⟨T', limT, deg⟩ := L.exists_of_degGE (S := T) (a := -(exp u / θ))
      (hT.mono fun i h => ⟨h.2.1, le_of_eq_of_le (by rw [exp_far_frequency]; ring) h.2.2⟩)
    exact ⟨T', le_of_tendsto (limT.tendsto_dist (lim u)) (hT.mono fun _ h => h.1), deg⟩
  · have key (a b : ℝ) : Tendsto (fun i => relAt P p (θ * exp (u + log (c.factor i))) (A (a + log (c.factor i)))
        (A (b + log (c.factor i)))) c.filter (𝓝 (relAt (P.map D.hom) p (θ * exp u) (A' a) (A' b))) := by
      refine (((lim a).tendsto_lengthMod (lim b) (D.lim_smul_hom (θ * exp u) (P p))).div_const _).congr fun i => ?_
      rw [relAt, exp_far_frequency, ← mul_assoc]
      ring
    refine le_of_tendsto ((key _ _).add (key _ _)) (k.mono fun i k => ?_)
    rw [add_right_comm]
    exact k.distAt_le p mem large

protected theorem Algebraic.far [c.IsFar] (h : Algebraic P atTop 𝓠 A) : Algebraic (P.map D.hom) ⊤ 𝓠 (far L A) := fun ε pos => (h ε pos).imp fun _ k => ⟨k.1, k.2.of_subLim L (h.subLim_far L)⟩

theorem Invariant.extension {φ} (h : Invariant P l Q ε A) (e : G.Extension G' φ) :
    Invariant (P.map φ) l Q ε fun u => e.sub (A u) := by
  have key (p t) (S T : G.Sub) : relAt (P.map φ) p t (e.sub S) (e.sub T) = relAt P p t S T := by
    rw [relAt, relAt, ← e.lengthMod_sub, map_smul]; rfl
  refine h.imp fun _ h => ⟨h.1, h.2.mono fun _ h =>
    ⟨by simpa only [e.dist_sub] using h.dist_le, ?_, by simpa only [distAt, key] using h.distAt_le⟩⟩
  obtain ⟨T, d, k⟩ := h.height
  exact ⟨e.sub T, by simpa, e.degGE_sub k⟩

theorem Algebraic.extension {φ} (h : Algebraic P l 𝓠 A) (e : G.Extension G' φ) :
    Algebraic (P.map φ) l 𝓠 fun u => e.sub (A u) := fun ε pos => (h ε pos).imp fun _ k => ⟨k.1, k.2.extension e⟩

variable (G G') in
structure Passage where
  {ι : Type}
  scales : Scales ι
  [isFar : scales.IsFar]
  {Λ₁ : DepthSpace}
  {G₁ : Ground Λ₁}
  {D : scales.DepthLimit (fun _ => Λ) Λ₁}
  limit : scales.GroundLimit D (fun _ => G) G₁
  {φ : DepthHom Λ₁ Λ'}
  extension : G₁.Extension G' φ

attribute [instance] Passage.isFar

def Passage.depth (Φ : Passage G G') : DepthHom Λ Λ' := Φ.φ.comp Φ.D.hom

def Passage.family (Φ : Passage G G') (A : ℝ → G.Sub) (u : ℝ) : G'.Sub := Φ.extension.sub (far Φ.limit A u)

end FontaineMazurTheory.Monodromy
