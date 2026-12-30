import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.ZariskiClosure
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.UnitaryPart
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.JordanDecomposition
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.BlockMatrixClosure

set_option autoImplicit false

noncomputable section

open Matrix Topology Filter MainClauses.ArithmeticGeometry.SatoTateMaximalCompact MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Pairs

namespace MainClauses.ArithmeticGeometry.Name

namespace Near

variable {m : Type} [Fintype m] [DecidableEq m]

theorem zariskiClosure_mono {A B : Set (GL m ℂ)} (h : A ⊆ B) : zariskiClosureGL A ⊆ zariskiClosureGL B := zariskiClosure_subset_of_subset (h.trans (subset_zariskiClosureGL B))

theorem mul_mem_zariskiClosure {A B C : Set (GL m ℂ)} {x y : GL m ℂ} (hx : x ∈ zariskiClosureGL A) (hy : y ∈ zariskiClosureGL B) (hC : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ C) : x * y ∈ zariskiClosureGL C := by
  refine ZariskiClosure.mem_zariskiClosureGL fun f hf h => ?_
  have h1 : ∀ d ∈ B, f (x * d * 1) = 0 := fun d hd => by
    simpa using ZariskiClosure.vanish _ _ (ZariskiClosure.move 1 d f hf) (fun e he => h _ (by simpa using hC e he d hd)) x hx
  simpa using ZariskiClosure.vanish _ _ (ZariskiClosure.move x 1 f hf) h1 y hy

theorem inv_mem_zariskiClosure {A C : Set (GL m ℂ)} {x : GL m ℂ} (hx : x ∈ zariskiClosureGL A) (hC : ∀ a ∈ A, a⁻¹ ∈ C) : x⁻¹ ∈ zariskiClosureGL C :=
  ZariskiClosure.mem_zariskiClosureGL fun f hf h => ZariskiClosure.vanish _ _ (ZariskiClosure.inv f hf) (fun e he => h _ (hC e he)) x hx

theorem notMem_zariskiClosure_union {A B : Set (GL m ℂ)} {x : GL m ℂ} (ha : x ∉ zariskiClosureGL A) (hb : x ∉ zariskiClosureGL B) : x ∉ zariskiClosureGL (A ∪ B) := by
  intro h
  refine ha fun f hf => by_contra fun f0 => hb fun g hg => ?_
  have := h (f * g) fun y hy => by
    rw [map_mul]
    exact hy.elim (fun hy => mul_eq_zero_of_left (hf y hy) _) fun hy => mul_eq_zero_of_right _ (hg y hy)
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left f0

theorem part_blk {M s : Matrix m m ℂ} (h : IsPart (fun α : ℂ => α / ‖α‖) M s) (a : ℂ) :
    IsPart (fun α : ℂ => α / ‖α‖) (blk m (M, a)) (blk m (s, a / ‖a‖)) :=
  st_part.blocks h (st_part.diagonal (fun α : ℂ => α / ‖α‖) fun _ : Unit => a)

theorem part_mem (g s : GL m ℂ) (h : IsPart (fun α : ℂ => α / ‖α‖) g.val s.val) {N : ℕ} (hN : 0 < N) :
    s ∈ zariskiClosureGL (Set.range fun c : ℤ => g * (g ^ N) ^ c) := by
  intro f hf
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N := ⟨_, Complex.isPrimitiveRoot_exp N hN.ne'⟩
  have z0 : ζ ≠ 0 := hζ.ne_zero hN.ne'
  obtain ⟨E, hE⟩ : ∃ E : GL m ℂ × ℂˣ →* GL (m ⊕ Unit) ℂ, ∀ p, (E p).val = blk m (p.1.val, p.2.val) :=
    ⟨((blk m).comp ((Units.coeHom _).prodMap (Units.coeHom _))).toHomUnits, fun _ => rfl⟩
  have h1 := part_blk h ζ
  rw [hζ.norm'_eq_one hN.ne', Complex.ofReal_one, div_one] at h1
  have h2 := (st_jordan zariskiClosureProperties_holds st_part).mem (E (g, Units.mk0 ζ z0)) (E (s, Units.mk0 ζ z0)) isMult (by rw [hE, hE]; exact h1)
    (MvPolynomial.rename (fun p => (Sum.inl p.1, Sum.inl p.2)) f *
      ∑ i ∈ Finset.range N, (MvPolynomial.X (Sum.inr (), Sum.inr ()) * MvPolynomial.C ζ⁻¹) ^ i)
  simp only [map_mul, map_sum, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_rename] at h2
  have h3 := h2 (by
    rintro _ ⟨k, rfl⟩
    simp only [← map_pow E]
    rw [hE, blk_last]
    have e : (((g, Units.mk0 ζ z0) ^ k).2.val : ℂ) = ζ ^ k := by simp
    simp only [e]
    by_cases c : ζ ^ k * ζ⁻¹ = 1
    · refine mul_eq_zero_of_left ?_ _
      obtain ⟨c, hc⟩ := (hζ.zpow_eq_one_iff_dvd ((k : ℤ) - 1)).1 (by rw [zpow_sub_one₀ z0, zpow_natCast]; exact c)
      refine hf (g ^ k) ⟨c, ?_⟩
      show g * (g ^ N) ^ c = g ^ k
      rw [← zpow_natCast g N, ← _root_.zpow_mul, ← hc, ← _root_.zpow_one_add, add_sub_cancel, zpow_natCast]
    · refine mul_eq_zero_of_right _ ?_
      rw [geom_sum_eq c, mul_pow, pow_right_comm, inv_pow, hζ.pow_eq_one]
      simp)
  rw [hE, blk_last] at h3
  refine (mul_eq_zero.1 h3).resolve_right ?_
  simp [z0, hN.ne']

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (R : Γ →* GL m ℂ)

def grp : Subgroup (GL m ℂ × Γ) where
  carrier := {p | ∀ S ∈ 𝓝 p.2, p.1 ∈ zariskiClosureGL (R '' S)}
  one_mem' S hS := subset_zariskiClosureGL _ ⟨1, mem_of_mem_nhds hS, map_one R⟩
  mul_mem' {p q} hp hq S hS := by
    obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.1 ((continuous_mul.continuousAt (x := (p.2, q.2))).preimage_mem_nhds hS)
    refine mul_mem_zariskiClosure (hp A hA) (hq B hB) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact ⟨a * b, h (Set.mk_mem_prod ha hb), map_mul R a b⟩
  inv_mem' {p} hp S hS := by
    refine inv_mem_zariskiClosure (hp _ ((continuous_inv.continuousAt (x := p.2)).preimage_mem_nhds hS)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, ha, map_inv R a⟩

theorem mem_grp (y : GL m ℂ) (g : Γ) : (y, g) ∈ grp R ↔ ∀ S ∈ 𝓝 g, y ∈ zariskiClosureGL (R '' S) := Iff.rfl

theorem isClosed_grp : IsClosed (grp R : Set (GL m ℂ × Γ)) := by
  refine isClosed_iff_frequently.2 fun p hp S hS => by_contra fun h => ?_
  have h1 : ∀ᶠ q : GL m ℂ × Γ in 𝓝 p, q.1 ∉ zariskiClosureGL (R '' S) :=
    continuous_fst.continuousAt.preimage_mem_nhds ((ZariskiClosure.isClosed _).isOpen_compl.mem_nhds h)
  have h2 : ∀ᶠ q : GL m ℂ × Γ in 𝓝 p, S ∈ 𝓝 q.2 := continuous_snd.continuousAt.eventually (eventually_mem_nhds_iff.2 hS)
  obtain ⟨q, a, b, c⟩ := (hp.and_eventually (h1.and h2)).exists
  exact b (a S c)

theorem point {S : Set Γ} (hS : IsCompact S) {y : GL m ℂ} (hy : y ∈ zariskiClosureGL (R '' S)) : ∃ g ∈ S, (y, g) ∈ grp R := by
  by_contra h
  refine hS.induction_on (p := fun T => y ∉ zariskiClosureGL (R '' T)) ?_ (fun s t st ht hs => ht (zariskiClosure_mono (Set.image_mono st) hs))
    (fun s t hs ht => by rw [Set.image_union]; exact notMem_zariskiClosure_union hs ht) (fun g hg => ?_) hy
  · intro h0
    simpa using h0 1 (by simp)
  · by_contra h'
    exact h ⟨g, hg, fun T hT => by_contra fun c => h' ⟨T, mem_nhdsWithin_of_mem_nhds hT, c⟩⟩

theorem part (hΓ : ∀ O ∈ 𝓝 (1 : Γ), ∃ V : Subgroup Γ, V.index ≠ 0 ∧ (V : Set Γ) ⊆ O) (φ : Γ) (s : GL m ℂ)
    (h : IsPart (fun α : ℂ => α / ‖α‖) (R φ).val s.val) : (s, φ) ∈ grp R := by
  intro S hS
  obtain ⟨V, hV, sub⟩ := hΓ ((fun v => φ * v) ⁻¹' S) ((continuous_const_mul φ).continuousAt.preimage_mem_nhds (by simpa using hS))
  obtain ⟨N, hN, -, mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hV φ
  refine zariskiClosure_mono ?_ (part_mem _ s h hN)
  rintro _ ⟨c, rfl⟩
  exact ⟨φ * (φ ^ N) ^ c, sub (V.zpow_mem mem c), by simp⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group Γ] in
theorem emb_mem {R' : Γ → GL (m ⊕ Unit) ℂ} {P : Γ → Matrix m m ℂ} {c : Γ → ℂ} (hR : ∀ g, (R' g).val = blk m (P g, c g)) (S : Set Γ) (x : GL m ℂ) :
    emb m x ∈ zariskiClosureGL (R' '' S) ↔ ∀ f : MvPolynomial (Option (m × m)) ℂ,
      (∀ g ∈ S, f.eval (FontaineMazurTheory.SatoTate.coordinates (P g) (c g)) = 0) → f.eval (FontaineMazurTheory.SatoTate.coordinates x.val 1) = 0 := by
  constructor
  · intro hg f hf
    obtain ⟨f', h'⟩ := up f
    refine (h' (x.val, 1)).symm.trans (hg f' ?_)
    rintro _ ⟨g, a, rfl⟩
    rw [hR, h']; exact hf g a
  · intro hg f' hf
    obtain ⟨f, h'⟩ := down f'
    refine (h' (x.val, 1)).trans (hg f fun g a => ?_)
    have := hf _ ⟨g, a, rfl⟩
    rw [hR, h'] at this; exact this

end Near

end MainClauses.ArithmeticGeometry.Name
