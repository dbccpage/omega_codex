import Gln.GaussianModel.RationalPoints.Smearing.Remainder
import Gln.GaussianModel.RationalPoints.Height.Lattice
import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Defs
import Gln.GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub
variable {k : Type} [Field k] {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {w : ℕ} {K : L.Sub (Fin w)}
  {ρ : L.Map (Fin w) Unit} {Φ : L.Sub (Fin w ⊕ Unit)} {X V : L.Sub ι} {Y : L.Sub κ}

theorem up_mem (P : Class L) (h : P K) (x : P X) : P (up K X) := by unfold up; in_class

theorem ht_up_le (h : Bdl K) (x : Bdl X) : ht (up K X) ≤ ht X + Nat.card ι * ht K := by
  grw [up, ht_sup_le (Bdl.map x) (Bdl.left h), ht_map_le _ x, ht_left h]

theorem bundle_of_bundle_pack (p : IsPacking Φ) (n : Bdl Φ) (i : Indep K Φ) (b : Bdl (pack Φ K)) : Bdl K := by
  have u := Bdl.left (κ := Fin w) (Bdl.unpack n b)
  rw [p.packs.unpack_pack] at u
  rw [← p.pack_left i, ← (p.along _).pack_inf_base]
  refine Bdl.pack (Bdl.packAlong n) ?_
  convert u using 1; ext; simp [forall_and]; exact fun _ => forall_comm

namespace IsRem
variable (h : IsRem K ρ)
include h

theorem comap_up (X : L.Sub ι) : (up K X).comap (low w ι) = X := by ext; simp [h.mem_up, h.apply_low]

theorem rk_up (X : L.Sub ι) : rk (up K X) = rk X + Nat.card ι * rk K := by
  have := h.rk_rem (up K X)
  rw [rem, exc, sup_eq_left.2 (show K.left ι ≤ up K X from le_sup_right), h.comap_up, rk_left] at this; linarith

theorem ht_up_le_of_fills [Nonempty ι] (p : IsPacking Φ) (n : Neutral Φ) (b : Bdl K) (x : Bdl X) (v : Bdl V) (i : Indep K Φ) (j : Indep X Φ)
    (l : V ≤ lift Φ K X) (r : w * (rk V - rk (V ⊓ (pack Φ K).pow ι)) = rk X) :
    ht (up K X) ≤ Nat.card ι * ht K - w * (ht (V ⊓ (pack Φ K).pow ι) - ht V) := by
  have q : (0 : ℝ) < w := Nat.cast_pos.2 p.nonempty.some.pos
  have u : Indep ((up K X).reindex (.prodComm ..)) Φ := (Apart Φ).reindex (up_mem (Apart Φ) i j)
  have e : V ⊔ (pack Φ K).pow ι = lift Φ K X := by
    refine eq_of_le_of_rk_le (sup_le l ?_) ?_
    · rw [← p.pack_right]; exact pack_mono (le_trans (fun _ m => by simpa using m) (comap_mono _ le_sup_right))
    · have := rk_sup_add_inf V ((pack Φ K).pow ι)
      rw [rk_pow, p.rk_pack i, Nat.card_fin] at this
      rw [lift, p.rk_packAlong u, rk_reindex, h.rk_up, Nat.card_fin, ← r, add_div, mul_div_cancel_left₀ _ q.ne', mul_div_assoc]; linarith
  have := ht_sup_add_inf v (Bdl.pow (κ := ι) (Bdl.pack n.1 b))
  rw [e, lift, p.ht_packAlong n (Bdl.reindex (up_mem _ b x)) u, ht_reindex _ (up_mem _ b x), ht_pow (Bdl.pack n.1 b), p.ht_pack n b i, Nat.card_fin] at this
  field_simp at this; linarith

variable [Module k L.M] [Scalars k L]

variable (k) in
theorem exists_operator (p : IsPacking Φ) : ∃ (θ : L.M →ₗ[k] L.M) (G : L.Sub (Unit ⊕ Unit)), IsGraph G θ ∧ (∀ P : Class L, P K → P Φ → P G) ∧
    ∀ {ι : Type} [Finite ι] (X : L.Sub ι) x, x ∈ lift Φ K X ↔ (fun i => θ (x i)) ∈ X := by
  choose π m using fun y : L.M => p.packs.target fun _ => y
  have g : IsGraph (ρ.graph.relComp Φ.relSymm) fun y => ρ (π y) () := fun x => by
    have e u : Sum.elim u (fun _ => x (.inl ())) ∈ Φ ↔ u = π (x (.inl ())) := ⟨fun a => (p.packs.eq_iff a (m _)).2 rfl, fun a => a ▸ m _⟩
    have : (ρ.graph.relComp Φ.relSymm).Rel (fun _ => x (.inl ())) (fun _ => x (.inr ())) ↔ ρ (π (x (.inl ()))) = fun _ => x (.inr ()) := by
      simp only [rel_relComp, rel_relSymm, Lin.Map.rel_graph]; simp [Lin.Sub.Rel, e]
    rwa [Lin.Sub.Rel, show Sum.elim _ _ = x by ext (_ | _) <;> rfl, funext_iff, Unique.forall_iff, eq_comm] at this
  have e y := (g (Sum.elim (fun _ => y) fun _ => ρ (π y) ())).2 rfl
  refine ⟨⟨⟨fun y => ρ (π y) (), fun x y => ((g _).1 (add_mem (e x) (e y))).symm⟩, fun a y => ((g _).1 (smul_mem _ a (e y))).symm⟩, _, g,
    fun P a b => P.relComp (h.hasMap P a) (P.relSymm b), fun {ι} _ X x => ?_⟩
  rw [lift, (p.along ι).mem_pack_iff (x := fun q => π (x q.1) q.2) (mem_packAlong.2 fun i => m (x i)), mem_reindex, h.mem_up]; rfl

theorem mixed_le_lift (p : IsPacking Φ) (i : Indep K Y) (j : Indep Φ Y) (l : V ≤ lift Φ K X) (f : Matrix (ι × κ) μ k) :
    (V.left κ ⊔ Y.right ι).scalarComap f ≤ lift Φ K ((X.left κ ⊔ Y.right ι).scalarComap f) := fun x m => by
  obtain ⟨θ, G, g, c, e⟩ := h.exists_operator k p
  obtain ⟨a, u, b, v, s⟩ := mem_sup.1 (mem_scalarComap.1 m)
  rw [e, mem_scalarComap]
  exact mem_sup.2 ⟨fun q => θ (a q), mem_left.2 fun r => (e ..).1 (l (mem_left.1 u r)),
    fun q => θ (b q), mem_right.2 fun r => g.mem_of_indep (c (Apart Y) i j) (mem_right.1 v r), by ext; simp [act_natural, ← s]⟩

theorem canonical_le [Ground k] {R : Point k L} {V} (p : IsPacking Φ) (n : Neutral Φ) (b : Bdl K) (x : Bdl (R line)) (v : Bdl V) (i : Indep K Φ)
    (j : Indep (R pencil) Φ) (l : V ≤ lift Φ K (R pencil)) (r : w * (rk V - rk (V ⊓ (pack Φ K).pow _)) = 1) :
    R.canonical ≤ w * (ht (pack Φ K) - (ht (V ⊓ (pack Φ K).pow _) - ht V)) := by
  let e : Mat Unit (Fin w) := .of fun x a => if a.1 = 0 then x () else 0
  have u {ι : Type} [Finite ι] (X : L.Sub ι) : Height.onLattice e K X = up K X := by
    rw [up, sup_comm, Height.onLattice]; congr 1; ext; simp [e]
  have a := Point.canonical_le_lattice e x b fun y m => funext fun _ => (h.apply_low (y ())).symm.trans (h.eq_iff.2 (by simpa [e] using m))
  have c := h.ht_up_le_of_fills p n b (Point.mem x _) v i j l (by
    rw [r, R.rk_eq .pencil 0, eq_comm, Nat.cast_eq_one]; exact finrank_span_singleton (v := ![(0 : k), 1]) (by simp))
  rw [u, u] at a
  rw [mul_sub, p.ht_pack n b i, Nat.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 p.nonempty.some.pos.ne')]
  rw [Nat.card_fin, Nat.cast_two] at c; linarith [ht_nonneg (up_mem _ b (Bdl.top (ι := Unit)))]

end IsRem
end GaussianFoundations.Points.Smear
