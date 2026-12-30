import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.DiffuseExistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.LocalRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Subquotient

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Weak.Mean (halfOddEmbedding)

variable {B : Ground} {I J S F α β : Type} [Countable I] [Countable J] [Ring S] [OpField F] [Fintype α] [Fintype β] {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J} {m k : ℕ}

theorem exists_odd_kernel {S : Type} (f : S → F) (inv : ∀ (g : 𝔖) a, ∃ b, spare g • f b = f a) : ∃ e, ∀ z, od e ∣ z ↔ ∀ a, f a * z = 0 := by
  let Z := ⨅ a, Mx.ker (diagonal fun _ : Unit => f a)
  have mem v : v ∈ Z ↔ ∀ a, f a * v () = 0 := by simp [Z, funext_iff, mulVec_diagonal, Unique.forall_iff]
  obtain ⟨Q, e⟩ := Weak.exists_odd_img (Z := Z) (.iInf fun _ => saturated_bot.comap _) fun g v m => (mem _).2 fun a =>
    let ⟨b, k⟩ := inv g a; by rw [← k, Pi.smul_apply, ← smul_mul', (mem v).1 m, smul_zero]
  exact ⟨Q () (), fun z => .trans (e ▸ ⟨fun ⟨u, k⟩ => ⟨fun _ => u, funext fun _ => by simp [mulVec, dotProduct, k]⟩,
    fun ⟨u, k⟩ => ⟨u (), by simpa [mulVec, dotProduct] using (congrFun k ()).symm⟩⟩) (mem fun _ => z)⟩

theorem exists_cut (r ρ : S →+* F) (u v : Fin (k + 1) → F) (o : ∀ (g : 𝔖) l, spare g • u l = u l ∧ spare g • v l = v l) (sum : ∀ a, ρ a = ∑ l, u l * r a * v l)
    (inv : ∀ (g : 𝔖) a, ∃ b, spare g • r b = r a) : ∃ π : Weak.Piece F (k + 1), (∀ a, π.Keeps (move halfOddEmbedding (r a)) ∧ π.sum (move halfOddEmbedding (r a)) = move halfOddEmbedding (ρ a)) ∧
      (∀ i j, Lies (odd '' .range odd) (π.p i * π.q j)) ∧ (∀ i, Lies (.range odd) (π.p i) ∧ Lies (.range odd) (π.q i)) ∧ Lies (.range odd) π.e ∧ Lies (.range odd) π.e₀ := by
  obtain ⟨Φ, smul, diag, units, -⟩ := Weak.Mean.exists_folding F (Fin (k + 1))
  simp only [← diag]
  obtain ⟨σ, val⟩ : ∃ σ : S →+* F, ∀ a, Φ (diagonal fun _ => r a) = σ a := ⟨Φ.comp ((scalar _).comp r), fun _ => rfl⟩
  obtain ⟨p, q, fix, key, mul, first⟩ : ∃ p q : Fin (k + 1) → F, (∀ (g : 𝔖) l, spare g • p l = p l ∧ spare g • q l = q l) ∧ (∀ a i j, p i * σ a * q j = Φ (single i j (ρ a))) ∧
      (∀ i j, q i * p j = if i = j then q 0 * p 0 else 0) ∧ ∀ i, p i = Φ (single i 0 1) * p 0 ∧ q i = q 0 * Φ (single 0 i 1) := by
    refine ⟨fun l => Φ (.of fun i j => if l = i then u j else 0), fun l => Φ (.of fun i j => if l = j then v i else 0), fun g l => ?_, fun a i j => ?_, fun i j => ?_, fun i => ?_⟩
    · constructor <;> rw [← smul] <;> congr 1 <;> ext <;> simp [o g]
    · rw [← val, ← map_mul, ← map_mul]; congr 1; ext x y; rw [mul_apply]; by_cases n : i = x <;> simp [n, sum, single_apply]
    · simp only [← map_mul]; split_ifs with n; exacts [congrArg Φ (by ext; simp [mul_apply, n]), (congrArg Φ (by ext; simp [mul_apply, n])).trans Φ.map_zero]
    · constructor <;> rw [← map_mul] <;> refine congrArg Φ ?_ <;> ext <;> simp [mul_apply, single_apply, ite_and]
  simp only [val]
  replace inv (g : 𝔖) a : ∃ b, spare g • σ b = σ a := (inv g a).imp fun b e => by rw [← val, ← val, ← smul]; congr 1; ext; simp [diagonal_apply, e]
  have pq i j : p i * q j = Φ (single i j 1) := by simpa using key 1 i j
  have zero a b : p 0 * σ a * (1 - q 0 * p 0) * (σ b * q 0) = 0 := by
    have := key (a * b) 0 0
    rw [map_mul ρ, ← single_mul_single_same _ 0 (0 : Fin (k + 1)) 0, map_mul Φ, ← key, ← key, map_mul] at this
    linear_combination (norm := noncomm_ring) this
  obtain ⟨e, top⟩ := exists_odd_kernel (p 0 * σ · * (1 - q 0 * p 0)) fun g a => (inv g a).imp fun _ e => by simp [smul_sub, e, fix g]
  obtain ⟨f, bot⟩ := exists_odd_kernel (p 0 * σ ·) fun g a => (inv g a).imp fun _ e => by simp [e, fix g]
  have x := (top _).1 dvd_rfl; have y := (bot _).1 dvd_rfl
  have lies {z : F} (h : ∀ g : 𝔖, spare g • z = z) : Lies (.range odd) z := by simpa using Weak.lies_of_spare Set.countable_empty fun g _ => h g
  refine ⟨⟨p, q, _, od e, od f, mul, by simp only [pq, ← map_sum, sum_single_one, Φ.map_one], fun i => .trans ((top _).2 fun a => by simpa using zero a 1) ⟨_, (first i).2⟩,
    fun i => by rw [(first i).1, mul_assoc, show p 0 * od f = 0 by simpa using y 1, mul_zero], (bot _).2 fun a => (mul_assoc ..).symm.trans (x a)⟩,
    fun b => ⟨⟨(top _).2 fun a => ?_, (bot _).2 fun a => by simpa [mul_assoc] using y (a * b)⟩, by simp only [Weak.Piece.sum_apply, key, ← map_sum, sum_single_eq_diagonal]⟩,
    fun i j => (pq i j).symm ▸ units i j, fun i => ⟨lies (fix · i |>.1), lies (fix · i |>.2)⟩, lies_range_odd_oddEmbedding _, lies_range_odd_oddEmbedding _⟩
  linear_combination (norm := (simp only [map_mul]; noncomm_ring)) x (a * b) - p 0 * σ a * q 0 * x b + zero a b * (p 0 * od e)

theorem isCopy_halfOddEmbedding : Ground.IsCopy (moveHom halfOddEmbedding : F →+* F) :=
  ⟨fun g _ => (Weak.Mean.smul_move (g := spare g) (fun t => by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp) _).symm,
    fun l => (congrArg (Lies _) (Weak.Mean.move_self (J := halfOddEmbedding) l (by simp))).mpr l⟩

namespace Ground

structure Cell.Cover (c : B.Cell 𝒰) where
  k : ℕ
  ρ (m : ℕ) : B.seqs I →+* Op (c.Λ m).L
  diffuse (m : ℕ) : B.IsDiffuse 𝒰 m (ρ m)
  piece (m : ℕ) : Weak.Piece (Op (c.Λ m).L) k
  sum (m : ℕ) (a : B.seqs I) : (piece m).Keeps (ρ m a) ∧ (piece m).sum (ρ m a) = QuaternionForms.move halfOddEmbedding (c.ρ m a)
  units (m : ℕ) (i j : Fin k) : Lies (odd '' .range odd) ((piece m).p i * (piece m).q j)
  lies (m : ℕ) : (∀ i, Lies (.range odd) ((piece m).p i) ∧ Lies (.range odd) ((piece m).q i)) ∧ Lies (.range odd) (piece m).e ∧ Lies (.range odd) (piece m).e₀

theorem Cell.exists_cover {c : B.Cell 𝒰} (h : ∀ m, B.IsCovered 𝒰 k m (c.ρ m)) : ∃ V : c.Cover, V.k = k + 1 := by
  choose ν _ u v ρ le d o sum using h
  have f m : ν m ↪ Fin (k + 1) := (Function.Embedding.nonempty_of_card_le (by simpa using (le m).trans k.le_succ)).some
  choose π x y z using fun m => exists_cut (ρ m) (c.ρ m) (Function.extend (f m) (u m) 0) (Function.extend (f m) (v m) 0)
    (fun g l => by obtain ⟨l, rfl⟩ | n := em (∃ i, f m i = l); exacts [by simpa only [(f m).injective.extend_apply] using o m g l, by simp [n]])
    (fun a => (sum m a).trans (Fintype.sum_of_injective _ (f m).injective _ _ (fun _ n => by simp [Function.extend_apply' _ _ _ n]) (by simp [(f m).injective.extend_apply])))
    fun g a => ⟨copy g⁻¹ a, ((d m).smul g (smul_inv_smul g a.1).symm).symm⟩
  exact ⟨⟨_, _, fun m => (d m).map isCopy_halfOddEmbedding, π, x, y, z⟩, rfl⟩

instance (c : B.Cell 𝒰) : Nonempty c.Cover := c.covered.elim fun _ h => (Cell.exists_cover h).nonempty

namespace Cell.Cover
variable {c : B.Cell 𝒰} (V : c.Cover)

abbrev cell : B.Cell 𝒰 := ⟨c.Λ, V.ρ, (V.diffuse · |>.smul), (V.diffuse · |>.const), ⟨1, fun m _ => by simp [(V.diffuse m).rank]⟩, 1, (V.diffuse · |>.isCovered)⟩

abbrev along (π : I → J) (h : 𝒰.map π = 𝒮) : (c.along π h).Cover := ⟨V.k, _, (V.diffuse · |>.along h), V.piece, fun m _ => V.sum m _, V.units, V.lies⟩

theorem loc {x} (h : B.IsLocal x) (m) : (V.piece m).Keeps (V.cell.loc m x) ∧ (V.piece m).sum (V.cell.loc m x) = QuaternionForms.move halfOddEmbedding (c.loc m x) := by
  obtain ⟨⟨_, -, f⟩, n, p, q, t, e, s⟩ := And.intro (h.follows V.cell m) (h.takes c m).full
  have k : (V.piece m).Keeps (V.cell.loc m x) := ⟨f _ fun a _ => (V.sum m a).1.1, f _ fun a _ => (V.sum m a).1.2⟩
  refine ⟨k, show _ = moveHom halfOddEmbedding _ from ?_⟩
  rw [← mul_one (c.loc m x), ← mul_one ((V.piece m).sum _), ← (moveHom halfOddEmbedding).map_one]; nth_rw 2 [RingHom.map_one]
  simp only [← s, Finset.mul_sum, map_sum, ← mul_assoc, (h.takes c m).eq (e _), map_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (· * _) ((congrArg _ (V.sum m (q j)).2.symm).trans
    ((k.mul (V.sum m _).1).symm.trans ((congrArg _ ((h.takes V.cell m).eq (e j))).trans (V.sum m _).2)))

end Cell.Cover

theorem exists_one (M : Matrix α β (B.seqs I)) : ∃ (k : ℝ) (z : _), ∀ {R : Type} [OpField R] (ψ : B.seqs I →+* R), Mx.rk (M.map ψ) = k * ‖ψ z‖ := by
  classical
  obtain e | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (α × β)
  · exact ⟨0, 0, fun ψ => by rw [zero_mul, Mx.rk_eq_zero]; exact Matrix.ext fun i j => e.elim (i, j)⟩
  have := Nonempty.intro p
  let N : Matrix (α × β) (α × β) _ := M.submatrix Prod.fst Prod.snd
  obtain ⟨K, _, j, mem⟩ := B.matrix
  obtain ⟨S, -, k, l⟩ := (Nominal.lies fun i j => (N i j).1).exists_countable
  obtain ⟨E, T, u, -, d, o⟩ := FormsAsCovers.Hall.exists_units (α × β) K k
  let f := ((Pi.constRingHom I _).comp j.toRingHom).codRestrict (B.seqs I) fun x => B.mem_seqs.2 fun _ => B.le (mem x)
  refine ⟨Fintype.card (α × β), ∑ i, ∑ j, f (E i j) * N i j, fun ψ => ?_⟩
  simp only [map_sum, map_mul]
  exact ((Mx.rk_submatrix_le (N.map ψ) (·, p.2) (p.1, ·)).antisymm (Mx.rk_submatrix_le (M.map ψ) ..)).trans (rk_fold ((u.map f).map ψ) (N.map ψ) fun a b i k =>
    Commute.map (x := f (E a b)) (y := N i k) (Subtype.ext (funext fun q => ((((l.apply i).apply k).apply q).apart (j.lies_iff.2 (o a b)) d).commute.symm)) ψ)

theorem IsDiffuse.eventually {ρ : B.seqs I →+* F} (h : B.IsDiffuse 𝒰 m ρ) {M : Matrix α β (B.seqs I)} {ω} (l : ω < Mx.rk (M.map ρ)) :
    ∀ᶠ i in 𝒰, ∀ ⦃K : Type⦄ [OpField K] (r : B.ring →+* K), (∀ x, ‖r x‖ = B.depth m x) → ω ≤ Mx.rk (M.map (r.comp (B.term i))) := by
  obtain ⟨k, z, e⟩ := exists_one M
  rw [e, h.rank] at l
  exact (((B.tendsto_depth m z.1).const_mul k).eventually_const_le l).mono fun i l _ _ r k => by rwa [e, RingHom.comp_apply, k]

namespace SplitsAt
variable (h : B.SplitsAt 𝒰) (c : B.Cell 𝒰) (m : ℕ)
include h

theorem map_eq {γ : Type} {a : Matrix γ β (B.seqs I)} {Q : Matrix γ α (B.seqs I)} {x : Matrix α β _} (l : ∀ i j, B.IsLocal (x i j))
    (e : a.map (B.generic 𝒰) = Q.map (B.generic 𝒰) * x) : a.map (c.ρ m) = Q.map (c.ρ m) * x.map (c.loc m) := Matrix.ext fun i k => by
  simp only [map_apply, mul_apply, ← h.loc_mk]
  exact .trans (b := h.loc c m (∑ j, ⟨_, h.isLocal (Q i j)⟩ * ⟨_, l j k⟩)) (congrArg (c.loc m) (by simpa [mul_apply] using congrFun₂ e i k)) (by simp only [map_sum, map_mul]; rfl)

theorem exists_left {x : Matrix α β (UltraPower B.E 𝒰)} (l : ∀ i j, B.IsLocal (x i j)) : ∃ (Q : Matrix (α ⊕ β) α (B.seqs I)) (a : Matrix _ β (B.seqs I)),
    a.map (B.generic 𝒰) = Q.map (B.generic 𝒰) * x ∧ Fintype.card α ≤ Mx.rk (Q.map (c.ρ m)) := by
  classical
  have split (M : Matrix (α ⊕ β) (α ⊕ β) _) : ∃ N : Matrix (α ⊕ β) _ (B.seqs I), N.map (B.generic 𝒰) * M = 0 ∧ Fintype.card (α ⊕ β) ≤ Mx.rk M + Mx.rk (N.map (c.ρ m)) := by
    obtain e | _ := isEmpty_or_nonempty (α ⊕ β)
    · exact ⟨0, by simp [-Fintype.card_sum]⟩
    obtain ⟨E, u, comm⟩ := (h.specialises c m).units M
    obtain ⟨e, z, l⟩ := (h (∑ i, ∑ j, B.generic 𝒰 (E i j) * M i j)).2
    refine ⟨.of fun i j => FormsAsCovers.Hall.entry E i j e, Matrix.ext fun i k => ?_, ?_⟩
    · have := congrArg (FormsAsCovers.Hall.entry (fun i j => B.generic 𝒰 (E i j)) i k) z
      simp only [Finset.mul_sum, map_sum, (u.map (B.generic 𝒰)).entry_mul fun a b => comm a b _ _] at this
      simpa [mul_apply, FormsAsCovers.Hall.entry_apply] using this
    have : ∑ i, ∑ j, E i j * FormsAsCovers.Hall.entry E i j e = e := by simp [u.mul_entry, ← Finset.mul_sum, ← Finset.sum_mul, u.sum]
    rw [rk_fold (u.map _) _ comm, rk_fold (u.map (c.ρ m)) ((Matrix.of fun i j => FormsAsCovers.Hall.entry E i j e).map (c.ρ m)) fun a b i j => (u.commute a b i j e).map (c.ρ m), ← mul_add]
    simp only [map_apply, of_apply, ← map_mul (c.ρ m), ← map_sum (c.ρ m), this]
    have k := (h.specialises c m).le (1 - e); have t := norm_le_norm_sub_add 1 (c.ρ m e)
    simp only [map_sub, RingHom.map_one, norm_one, generic_apply] at k t
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  obtain ⟨N, z, r⟩ := split ((fromRows x (1 : Matrix β β _) : Matrix (α ⊕ β) β (UltraPower B.E 𝒰)) * (fromCols 0 1 : Matrix β (α ⊕ β) (UltraPower B.E 𝒰)))
  have e : (-N.submatrix id .inr).map (B.generic 𝒰) = (N.submatrix id .inl).map (B.generic 𝒰) * x :=
    Matrix.ext fun i j => by simpa [mul_apply, one_apply, neg_eq_iff_add_eq_zero, add_comm] using congrFun₂ z i (.inr j)
  refine ⟨_, _, e, ?_⟩
  grw [Mx.rk_mul_le_left, Mx.rk_le_cols (fromRows x 1), show N.map (c.ρ m) = (N.submatrix id .inl).map (c.ρ m) * fromCols 1 (-x.map (c.loc m)) by
    rw [mul_fromCols, Matrix.mul_neg, ← h.map_eq c m l e]; ext _ (_ | _) : 1 <;> simp, Mx.rk_mul_le_left] at r
  simp at r; linarith

theorem rk_le {x : Matrix α β (UltraPower B.E 𝒰)} (l : ∀ i j, B.IsLocal (x i j)) (c' : B.Cell 𝒰) (same : ∀ a, ‖c.ρ m a‖ = ‖c'.ρ m a‖) :
    Mx.rk (x.map (c.loc m)) ≤ Mx.rk (x.map (c'.loc m)) := by
  obtain ⟨Q, a, e, r⟩ := h.exists_left c m l
  obtain ⟨k, z, one⟩ := exists_one a
  have : Mx.rk (a.map (c.ρ m)) = Mx.rk (a.map (c'.ρ m)) := by rw [one, one, same]
  rw [h.map_eq c m l e, h.map_eq c' m l e] at this
  linarith [Mx.rk_sylvester (Q.map (c.ρ m)) (x.map (c.loc m)), Mx.rk_mul_le_right (Q.map (c'.ρ m)) (x.map (c'.loc m))]

end SplitsAt

end Ground

end FormsAsCovers.Summit.Prime
