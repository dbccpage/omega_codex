import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PointLimits
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.Registers.PointLimit
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Registers
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime

noncomputable section

open Filter Topology Real FontaineMazurTheory.Registers

namespace FontaineMazurTheory.Fine.Passage

variable {Λ Λ' Λ'' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {G'' : Ground Λ''} [Registers G] [Registers G']
  [Registers G''] {ι κ Ω : Type} [Finite Ω] [Nonempty Ω] {φ : DepthHom Λ Λ'} {ψ : DepthHom Λ' Λ''} {l : Filter ι}
  {l' : Filter κ} {s : ι → ℝ} {s' : κ → ℝ}

def ofLimit {c : Scales ι} {D : c.DepthLimit (fun _ => Λ) Λ'} (L : c.GroundLimit D (fun _ => G) G')
    [keeps : L.KeepsRegisters] : Passage G G' D.hom c.filter fun i => log (c.factor i) where
  Lim := L.FiltLim
  coneAdd h k := h.coneAdd k
  perm g h := L.filtLim_perm h g
  rename f h := (L.rename f).filt h
  point := keeps.point
  tendsto_mean h := h.tendsto_mean
  tendsto_dist h k := h.tendsto_dist k
  tendsto_pairing {_ _ _ _ δ} hδ h k := by
    simpa only [exp_log (c.factor_pos _)] using
      h.tendsto_pairing k (D.lim_hom δ) (.of_forall fun i => smul_nonneg (c.factor_pos i).le hδ)

def extend (L : Passage G G' φ l s) (e : G'.Extension G'' ψ) [keeps : e.KeepsRegisters] :
    Passage G G'' (ψ.comp φ) l s where
  Lim x z := ∃ y, L.Lim x y ∧ e.filt y = z
  coneAdd := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, L.coneAdd h k, e.filt_coneAdd _ _⟩
  perm := by rintro _ _ g ⟨_, h, rfl⟩; exact ⟨_, L.perm g h, e.filt_perm _ _⟩
  rename := by rintro _ _ f ⟨_, h, rfl⟩; exact ⟨_, L.rename f h, e.filt_rename _ _⟩
  point p := ⟨_, L.point p, keeps.filt_point p⟩
  tendsto_mean := by rintro _ _ ⟨_, h, rfl⟩; simpa using L.tendsto_mean h
  tendsto_dist := by rintro _ _ _ _ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; simpa using L.tendsto_dist h k
  tendsto_pairing := by
    rintro _ _ _ _ δ hδ ⟨_, h, rfl⟩ ⟨_, k, rfl⟩
    simpa [e.pairing_filt (φ.nonneg hδ)] using L.tendsto_pairing hδ h k

theorem tendsto_curry {f : κ × ι → ℝ} {g : κ → ℝ} {a : ℝ} (outer : Tendsto g l' (𝓝 a))
    (inner : ∀ j, Tendsto (fun i => f (j, i)) l (𝓝 (g j))) : Tendsto f (l'.curry l) (𝓝 a) := fun _ mem =>
  (outer.eventually (eventually_mem_nhds_iff.2 mem)).mono fun j h => inner j h

def trans (L : Passage G G' φ l s) (M : Passage G' G'' ψ l' s') :
    Passage G G'' (ψ.comp φ) (l'.curry l) fun i => s' i.1 + s i.2 where
  Lim x z := ∃ y : κ → _, (∀ j, L.Lim (fun i => x (j, i)) (y j)) ∧ M.Lim y z
  coneAdd := fun ⟨_, h, h'⟩ ⟨_, k, k'⟩ => ⟨_, fun j => L.coneAdd (h j) (k j), M.coneAdd h' k'⟩
  perm := fun g ⟨_, h, h'⟩ => ⟨_, fun j => L.perm g (h j), M.perm g h'⟩
  rename := fun f ⟨_, h, h'⟩ => ⟨_, fun j => L.rename f (h j), M.rename f h'⟩
  point p := ⟨_, fun _ => L.point p, M.point p⟩
  tendsto_mean := fun ⟨_, h, h'⟩ => tendsto_curry (M.tendsto_mean h') fun j => L.tendsto_mean (h j)
  tendsto_dist := fun ⟨_, h, h'⟩ ⟨_, k, k'⟩ => tendsto_curry (M.tendsto_dist h' k') fun j => L.tendsto_dist (h j) (k j)
  tendsto_pairing := fun hδ ⟨_, h, h'⟩ ⟨_, k, k'⟩ => tendsto_curry (M.tendsto_pairing (φ.nonneg hδ) h' k') fun j => by
    have := (L.tendsto_pairing (smul_nonneg (exp_pos (s' j)).le hδ) (h j) (k j)).div_const (exp (s' j))
    simp only [map_smul, smul_smul, div_div, ← exp_add, add_comm _ (s' j)] at this
    exact this

theorem PointLim.tendsto_pair {L : Passage G G' φ l s} {x y : ι → Point G Ω} {x' y'} (h : L.PointLim x x')
    (k : L.PointLim y y') {δ : Λ} (hδ : 0 ≤ δ) : Tendsto (fun i => (G.pairingAt (exp (s i) • δ)).pair (x i) (y i)) l
      (𝓝 ((G'.pairingAt (φ δ)).pair x' y')) := by
  obtain rfl | pos := hδ.eq_or_lt
  · simpa [Ground.pairingAt, Traces.Points.Pairing.pair, Traces.Points.innerPairing, EuclideanCone.BusemannPairing.ofPoint] using
      h.tendsto_inner k
  have pos' (i) : 0 < exp (s i) • δ := smul_pos_depth (exp_pos _) pos
  have : 0 < φ δ := Depth.pos_of_size_pos (φ.nonneg hδ) (by simpa using size_pos pos)
  simpa [Ground.pairingAt_pair this, Ground.pairingAt_pair (pos' _), div_div] using
    (L.tendsto_pairing hδ h k).div_const (size δ)

theorem exists_pointLim [l.NeBot] (L : Passage G G' φ l s) {x : ι → Point G Ω} {y} (h : L.Lim (fun i => (x i).filt) y) :
    ∃ x', L.PointLim x x' := ⟨.mk y (L.isPoint h), h⟩

end Fine.Passage

theorem Monodromy.Follows.exists_passage {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} [Registers G] {α : Type*}
    {x : α → ℝ → RealFiltration G.Sub} {φ x'} (h : Follows G x G' φ x') :
    ∃ (_ : Registers G') (ι : Type) (l : Filter ι) (s : ι → ℝ) (L : Fine.Passage G G' φ l s),
      l.NeBot ∧ Tendsto s l atTop ∧ ∀ a u, L.Lim (fun i => x a (u + s i)) (x' a u) := by
  induction h with
  | first far L lim =>
    obtain ⟨R, _⟩ := L.exists_keepsRegisters
    exact ⟨R, _, _, _, .ofLimit L, inferInstance, tendsto_log_atTop.comp far.tendsto, lim⟩
  | far _ _ L lim ih =>
    obtain ⟨_, ι, l, s, M, _, far, h⟩ := ih
    obtain ⟨R, _⟩ := L.exists_keepsRegisters
    refine ⟨R, _, _, _, M.trans (.ofLimit L), forall_mem_nonempty_iff_neBot.1 fun _ mem => ?_,
      tendsto_atTop.2 fun b => eventually_curry_iff.2 (.of_forall fun j => ?_), fun a u => ⟨_, fun j => ?_, lim a u⟩⟩
    · obtain ⟨j, h⟩ := (mem_curry_iff.1 mem).exists
      exact ⟨_, h.exists.choose_spec⟩
    · dsimp only; exact (tendsto_atTop_add_const_left _ _ far).eventually_ge_atTop b
    · simp only [← add_assoc]; exact h a _
  | extend _ e ih =>
    obtain ⟨_, ι, l, s, M, ne, far, h⟩ := ih
    obtain ⟨R, _⟩ := e.exists_keepsRegisters
    exact ⟨R, ι, l, s, M.extend e, ne, far, fun a u => ⟨_, h a u, rfl⟩⟩

end FontaineMazurTheory
