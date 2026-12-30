import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.Steps

set_option autoImplicit false

noncomputable section

open Matrix Topology FontaineMazurTheory.SatoTate MvPolynomial

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Pairs

variable {n : Type} [Fintype n] [DecidableEq n]

variable (n) in
def blk : Matrix n n ℂ × ℂ →* Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ where
  toFun p := fromBlocks p.1 0 0 (diagonal fun _ => p.2)
  map_one' := by simp
  map_mul' p q := by simp [fromBlocks_multiply]

theorem blk_apply (p : Matrix n n ℂ × ℂ) : blk n p = fromBlocks p.1 0 0 (diagonal fun _ => p.2) := rfl

theorem blk_last (p : Matrix n n ℂ × ℂ) : blk n p (Sum.inr ()) (Sum.inr ()) = p.2 := by simp [blk_apply]

theorem blk_injective : Function.Injective (blk n) := by
  intro p q h
  refine Prod.ext ?_ ?_
  · ext i j
    simpa [blk_apply] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · rw [← blk_last p, h, blk_last]

theorem trace_blk (p : Matrix n n ℂ × ℂ) : (blk n p).trace = p.1.trace + p.2 := by
  simp [blk_apply, Matrix.trace]

variable (n) in
def emb : GL n ℂ →* GL (n ⊕ Unit) ℂ := Units.map ((blk n).comp (MonoidHom.inl _ _))

theorem emb_val (g : GL n ℂ) : (emb n g).val = blk n (g.val, 1) := rfl

theorem emb_isEmbedding : IsEmbedding (emb n) := by
  refine IsEmbedding.units_map ?_
  refine Function.LeftInverse.isEmbedding (f := fun M : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ => M.toBlocks₁₁) (fun _ => rfl) ?_ ?_
  · exact continuous_matrix fun i j => continuous_apply_apply (Sum.inl i) (Sum.inl j)
  · exact Continuous.matrix_fromBlocks continuous_id continuous_const continuous_const
      (continuous_const (y := diagonal fun _ : Unit => (1 : ℂ)))

theorem eval_subst {σ τ : Type} (x : τ → ℂ) (d : σ → MvPolynomial τ ℂ) (f : MvPolynomial σ ℂ) :
    eval x (aeval d f) = eval (fun i => eval x (d i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem up (f : MvPolynomial (Option (n × n)) ℂ) : ∃ f' : MvPolynomial ((n ⊕ Unit) × (n ⊕ Unit)) ℂ,
    ∀ p : Matrix n n ℂ × ℂ, eval (fun q => blk n p q.1 q.2) f' = eval (coordinates p.1 p.2) f := by
  refine ⟨aeval (fun o => o.elim (X (Sum.inr (), Sum.inr ())) fun q => X (Sum.inl q.1, Sum.inl q.2)) f, fun p => ?_⟩
  rw [eval_subst]
  congr 2
  funext o
  rcases o with _ | ⟨i, j⟩ <;> simp [blk_apply, coordinates]

theorem down (f' : MvPolynomial ((n ⊕ Unit) × (n ⊕ Unit)) ℂ) : ∃ f : MvPolynomial (Option (n × n)) ℂ,
    ∀ p : Matrix n n ℂ × ℂ, eval (fun q => blk n p q.1 q.2) f' = eval (coordinates p.1 p.2) f := by
  refine ⟨aeval (fun q => q.1.elim (fun i => q.2.elim (fun j => X (some (i, j))) fun _ => 0)
    fun _ => q.2.elim (fun _ => 0) fun _ => X none) f', fun p => ?_⟩
  rw [eval_subst]
  congr 2
  funext q
  rcases q with ⟨i | i, j | j⟩ <;> simp [blk_apply, coordinates]

omit [Fintype n] [DecidableEq n] in
theorem one (f : MvPolynomial (Option (n × n)) ℂ) : ∃ f' : MvPolynomial (n × n) ℂ,
    ∀ M : Matrix n n ℂ, eval (fun q => M q.1 q.2) f' = eval (coordinates M 1) f := by
  refine ⟨aeval (fun o => o.elim 1 X) f, fun p => ?_⟩
  rw [eval_subst]
  congr 2
  funext o
  rcases o with _ | ⟨i, j⟩ <;> simp [coordinates]

theorem exists_block_of_mem_zariskiClosure {D : Set (GL (n ⊕ Unit) ℂ)} (hD : ∀ x ∈ D, ∃ p, x.val = blk n p) {g} (hg : g ∈ zariskiClosureGL D) : ∃ p, g.val = blk n p := by
  refine ⟨(g.val.toBlocks₁₁, g.val (Sum.inr ()) (Sum.inr ())), ?_⟩
  ext i j
  have h := hg (X (i, j))
  simp only [eval_X] at h
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · refine h fun x hx => ?_
    obtain ⟨p, hp⟩ := hD x hx
    rw [hp]; rfl
  · refine h fun x hx => ?_
    obtain ⟨p, hp⟩ := hD x hx
    rw [hp]; rfl
  · rw [blk_last]

theorem mem_range {g : GL (n ⊕ Unit) ℂ} (h : ∃ p, g.val = blk n p) (h' : ∃ p, g⁻¹.val = blk n p)
    (h1 : g.val (Sum.inr ()) (Sum.inr ()) = 1) : g ∈ Set.range (emb n) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  have a : p * q = 1 := blk_injective (by rw [map_mul, map_one, ← hp, ← hq, Units.mul_inv])
  have b : q * p = 1 := blk_injective (by rw [map_mul, map_one, ← hp, ← hq, Units.inv_mul])
  rw [hp, blk_last] at h1
  refine ⟨⟨p.1, q.1, congrArg Prod.fst a, congrArg Prod.fst b⟩, Units.ext ?_⟩
  rw [emb_val, hp, ← h1]

theorem isMult : IsMult fun α : ℂ => α / ‖α‖ := by
  refine ⟨by simp, fun α _ β _ => ?_⟩
  simp only [norm_mul, Complex.ofReal_mul]
  rw [div_mul_div_comm]

end Pairs

open Pairs in
theorem st_pairs : St_Zar → St_Part → St_Jordan → St_Pairs := by
  intro Z T J Γ n _ _ _ P c
  obtain ⟨R, hR⟩ : ∃ R : Γ →* GL (n ⊕ Unit) ℂ, ∀ σ, (R σ).val = blk n ((P σ).val, c σ) :=
    ⟨((blk n).comp (((Units.coeHom _).comp P).prod c)).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ := Z.group R.range
  rw [MonoidHom.coe_range] at hG
  have mem : ∀ g, g ∈ G ↔ g ∈ zariskiClosureGL (Set.range R) := fun g => by rw [← hG]; rfl
  have RG : ∀ σ, R σ ∈ G := fun σ => (mem _).2 (subset_zariskiClosureGL _ ⟨σ, rfl⟩)
  have Gb : ∀ g ∈ G, ∃ p, g.val = blk n p := fun g hg =>
    exists_block_of_mem_zariskiClosure (by rintro _ ⟨σ, rfl⟩; exact ⟨_, hR σ⟩) ((mem g).1 hg)
  have Galg : IsAlg G := fun g hg => (mem g).2 (zariskiClosure_subset_of_subset hG.subset hg)
  have hH : ∀ g, g ∈ G.comap (emb n) ↔ ∀ f : MvPolynomial (Option (n × n)) ℂ,
      (∀ σ, f.eval (coordinates (P σ).val (c σ)) = 0) → f.eval (coordinates g.val 1) = 0 := by
    intro g
    rw [Subgroup.mem_comap, mem]
    constructor
    · intro hg f hf
      obtain ⟨f', h'⟩ := up f
      refine (h' (g.val, 1)).symm.trans (hg f' ?_)
      rintro _ ⟨σ, rfl⟩
      rw [hR, h']; exact hf σ
    · intro hg f' hf
      obtain ⟨f, h'⟩ := down f'
      refine (h' (g.val, 1)).trans (hg f fun σ => ?_)
      have := hf _ ⟨σ, rfl⟩
      rw [hR, h'] at this; exact this
  refine ⟨G.comap (emb n), G, emb n, R.codRestrict G RG, fun g => g.val (Sum.inr ()) (Sum.inr ()), hH, ?_, Galg, hG.subset,
    emb_isEmbedding.continuous, emb_isEmbedding.injective, Algebra.subset_adjoin (Or.inl ⟨_, _, rfl⟩), by simp, ?_, ?_, ?_, ?_,
    fun _ h => h, ?_, ?_⟩
  · intro g hg
    refine (hH g).2 fun f hf => ?_
    obtain ⟨f', h'⟩ := one f
    refine (h' _).symm.trans (hg f' fun x hx => ?_)
    exact (h' _).trans ((hH x).1 hx f hf)
  · intro g hg g' hg'
    obtain ⟨p, hp⟩ := Gb g hg
    obtain ⟨q, hq⟩ := Gb g' hg'
    simp only [Units.val_mul, hp, hq, ← map_mul, blk_last, Prod.snd_mul]
  · intro σ
    exact (congrFun (congrFun (hR σ) _) _).trans (blk_last _)
  · intro σ
    exact (congrArg Matrix.trace (hR σ)).trans (trace_blk _)
  · intro σ σ' h h'
    refine Subtype.ext (Units.ext ((hR σ).trans (Eq.trans ?_ (hR σ').symm)))
    rw [h, h']
  · intro K hK
    refine ⟨⟨?_, ?_⟩, fun C hC hle => ?_⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact ⟨hK.1.1 hk, blk_last _⟩
    · exact hK.1.2.image emb_isEmbedding.continuous
    · have hr : (C : Set (GL (n ⊕ Unit) ℂ)) ⊆ Set.range (emb n) := fun g hg =>
        mem_range (Gb g (hC.1 hg).1) (Gb _ (G.inv_mem (hC.1 hg).1)) (hC.1 hg).2
      have := hK.2 (y := C.comap (emb n)) ⟨fun g hg => (hC.1 hg).1, emb_isEmbedding.isInducing.isCompact_preimage' hC.2 hr⟩
        (Subgroup.map_le_iff_le_comap.1 hle)
      intro g hg
      obtain ⟨k, rfl⟩ := hr hg
      exact ⟨k, this hg, rfl⟩
  · intro σ t ht hc
    obtain ⟨s, hs⟩ := T.unit (ψ := fun α : ℂ => α / ‖α‖) (P σ) fun α hα => div_ne_zero hα (by simpa using hα)
    have h1 : ((fun α : ℂ => α / ‖α‖) ∘ fun _ : Unit => c σ) = fun _ => 1 := by
      funext _
      have : (t : ℂ) ≠ 0 := by simpa using ht.ne'
      simp [hc, abs_of_pos ht, this]
    have h2 := T.blocks hs (T.diagonal (fun α : ℂ => α / ‖α‖) fun _ : Unit => c σ)
    rw [h1] at h2
    have h3 : IsPart (fun α : ℂ => α / ‖α‖) (R σ).val (emb n s).val := by rw [hR]; exact h2
    refine ⟨s, Galg (zariskiClosure_subset_of_subset ?_ (J.mem _ _ isMult h3)), hs, h3⟩
    rintro _ ⟨k, rfl⟩
    exact subset_zariskiClosureGL _ (G.pow_mem (RG σ) k)

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
