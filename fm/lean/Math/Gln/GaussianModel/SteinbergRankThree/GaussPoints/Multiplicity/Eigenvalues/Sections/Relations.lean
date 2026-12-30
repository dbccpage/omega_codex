import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.Foundations.Sites.Packing

noncomputable section
namespace SteinbergRankThree.Gauss.Sections
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {F : Lin} [Tensor F] [Complete F] {k : SubField F} {ι κ : Type} [Finite ι] [Finite κ] {Λ u δ : ℝ} {R : Set Site}

theorem minimiser_le_comap {N A : F.Sub ι} {N' A' : F.Sub κ} {f : Mat ι κ} (l : 0 ≤ Λ) (n : k N) (n' : k N') (i : N ≤ N'.comap f)
    (a : A ≤ A'.comap f) : minimiser k Λ N A ≤ (minimiser k Λ N' A').comap f := by
  have h := isMinimiser n l A; have h' := isMinimiser n' l A'
  set K := minimiser k Λ N A; set K' := minimiser k Λ N' A'
  have le : K.map f ≤ N' := (gc f).l_le (h.le.trans i)
  refine (gc f).le_u (le_sup_left.trans (isMinimiser_of_le n' l (k.sup (k.map h.mem) h'.mem) (sup_le le h'.le) ?_).le_minimiser)
  have := h.mul_exc_sup_le_exc (k.comap (f := f) h'.mem)
  grw [show A ⊔ K'.comap f ≤ (A' ⊔ K').comap f from sup_le (a.trans (comap_mono f le_sup_left)) (comap_mono f le_sup_right)] at this
  have exc_map (Y) : exc (K.map f) Y = exc K (Y.comap f) := by
    have a := rk_exact f K; have b := rk_exact f (K ⊓ Y.comap f)
    rw [inf_assoc, inf_eq_right.2 (comap_mono f bot_le), Lin.Sub.map_inf_comap] at b
    unfold exc; linarith [rk_sup_add_inf K (Y.comap f), rk_sup_add_inf (K.map f) Y]
  rw [h'.eq, Hulls.excess_sup_eq_add₅, sup_comm _ K', Hulls.exc_sup_eq_sub_of_le le, exc_map, exc_map]; linarith

theorem perm_minimiser {N : F.Sub ι} (l : 0 ≤ Λ) (n : k N) (A g) : perm g (minimiser k Λ N A) = minimiser k Λ (perm g N) (perm g A) := by
  refine ((isMinimiser n l A).perm g).le_minimiser.antisymm ?_
  simpa using (perm g).mono ((isMinimiser (k.perm_mem g n) l (perm g A)).perm g⁻¹).le_minimiser

theorem rawHull_pack {Φ : F.Sub (ι ⊕ Unit)} {N A : F.Sub ι} (p : IsPacking Φ) (m : k Φ) (n : k N) (i : Indep N Φ) (j : Indep A Φ) (l : 0 ≤ Λ) :
    rawHull k Λ N A = Nat.card ι * rawHull k Λ (pack Φ N) (pack Φ A) := by
  have := p.nonempty
  have c : (0 : ℝ) < Nat.card ι := by simpa using Nat.card_pos
  refine le_antisymm ?_ ?_
  · have h := isMinimiser (k.pack m n) l (pack Φ A)
    generalize minimiser k Λ (pack Φ N) _ = K at h
    have le (X Y : F.Sub ι) : exc (pack (packAlong ι Φ) (X.left ι)) (pack (packAlong ι Φ) (Y.left ι)) ≤ Nat.card ι * exc X Y := by
      rw [← (p.along ι).exc_unpack_unpack, (p.along ι).unpack_pack, (p.along ι).unpack_pack]
      exact (excess_inf_inf ..).trans (by simp [exc, ← left_sup, mul_sub])
    have a := le (unpack Φ (pack Φ N)) (unpack Φ K); have b := le (unpack Φ K) (unpack Φ (pack Φ A))
    have e {X : F.Sub ι} (i : Indep X Φ) : pack (packAlong ι Φ) ((unpack Φ (pack Φ X)).left ι) = X := by
      conv_rhs => rw [← p.pack_left i, ← (p.along ι).pack_inf_base]
      rw [p.packs.unpack_pack]; congr 1; ext; simp [forall_and]; tauto
    rw [p.packs.exc_unpack_unpack] at a b; rw [e i] at a; rw [e j] at b
    grw [rawHull_le l (k.pack (k.packAlong m) (k.left (k.unpack m h.mem))), a, b, h.eq]; linarith
  · have h := isMinimiser n l A; have x := indep_minimiser (k := k) l i j
    grw [rawHull_le l (k.pack m h.mem), p.excess_pack_eq_div_card i x, p.excess_pack_eq_div_card x j, h.eq]; exact le_of_eq (by field_simp)

theorem tight {N A K : F.Sub ι} (h : IsMinimiser k (2 * u) N A K) (p : 0 < u) (d : δ ∈ Set.Ioc 0 (1 / 6))
    (lo : (1 - δ) * u * exc N A ≤ rawHull k u N A) (hi : rawHull k (u / δ) N A ≤ (1 + δ) * u * exc N A) :
    |exc N K - u * exc N A| ≤ 3 * δ * (u * exc N A) ∧ exc K A ≤ 2 * δ * exc N A := by
  have a := h.tangent p.le; have e := h.eq
  have b : rawHull k (2 * u) N A ≤ rawHull k (u / δ) N A := by gcongr; rw [le_div_iff₀ d.1]; nlinarith [d.2]
  have := mul_nonneg p.le (exc_nonneg K A); have := mul_nonneg (mul_nonneg d.1.le p.le) (exc_nonneg N A)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, le_of_mul_le_mul_left (by linarith) p⟩

theorem _root_.SteinbergRankThree.Gauss.IsLevel.rawHull_bounds_of_isLevel {N A : F.Sub Unit} (h : IsLevel k u δ (sys N A)) (n : k N) (p : 0 < u) (d : 0 < δ) :
    (1 - δ) * u * exc N A ≤ rawHull k u N A ∧ rawHull k (u / δ) N A ≤ (1 + δ) * u * exc N A := by
  have e {Λ} (l : 0 ≤ Λ) : rawHull k Λ N A = (sys N A).hull k Λ * exc N A := by
    simpa [mul_comm] using (Sys.rank_mul_hull (X := sys N A) (k := k) (by simpa) l).symm
  have := exc_nonneg N A
  rw [e p.le, e (by positivity)]; exact ⟨by grw [h.le], by grw [h.ge]⟩

theorem _root_.SteinbergRankThree.Gauss.IsLevel.tight {N A : F.Sub Unit} (h : IsLevel k u δ (sys N A)) (n : k N) (p : 0 < u) (d : δ ∈ Set.Ioc 0 (1 / 6)) :
    |exc N (minimiser k (2 * u) N A) - u * exc N A| ≤ 3 * δ * (u * exc N A) ∧ exc (minimiser k (2 * u) N A) A ≤ 2 * δ * exc N A :=
  (h.rawHull_bounds_of_isLevel n p d.1).elim (Sections.tight (isMinimiser n (by positivity) A) p d)

theorem exists_test (pk : k.HasPackings) (c : R.Countable) {X : F.Sub ι} (o : On Rᶜ X) : ∃ Y : Sys F, Y.Over k ⊤ ∧
    ∀ {N A : F.Sub Unit} {u δ}, k N → On R N → On R A → 0 < u → δ ∈ Set.Ioc 0 (1 / 6) → IsLevel k u δ (sys N A * Y) →
      |exc (N.pow ι) (minimiser k (2 * u) (N.pow ι) (A.pow ι ⊔ X)) - u * exc N A * (Nat.card ι - rk X)| ≤
        3 * δ * (u * exc N A * (Nat.card ι - rk X)) := by
  obtain rfl | t := eq_or_ne X ⊤
  · exact ⟨1, .one, fun {_ _ u _} n _ _ p _ _ => by rw [minimiser_eq_self (k.pow n) (by positivity) 
      (le_trans (by simp [exc]) (unnormalisedHull_nonneg (by positivity)))]; simp⟩
  have lt : rk X < Nat.card ι := by simpa using rk_strictMono t.lt_top
  have pos := (rk_nonneg X).trans_lt lt
  have : Nonempty ι := (Nat.card_pos_iff.1 (by simpa using pos)).1
  obtain ⟨S, s, x⟩ := exists_on X
  obtain ⟨Φ, p, m, f⟩ : ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On (R ∪ S)ᶜ Φ :=
    let ⟨Φ, p, m⟩ := pk ι; let ⟨g, f⟩ := exists_on_compl (c.union s) Φ; ⟨_, p.perm g, k.perm_mem g m, f⟩
  have r := p.rk_pack (X := X) (by sites)
  have y : On Rᶜ (pack Φ X) := Class.pack _ (by sites) o
  refine ⟨sys ⊤ (pack Φ X), Sys.over_sys.2 ⟨k.top, trivial, by simpa [excess_of_ge₂ le_top, r, div_lt_one pos]⟩, fun {N A u δ} n oN oA u0 d h => ?_⟩
  rw [sys_mul oN oA (Class.top _) y, inf_top_eq] at h
  have a : pack Φ (N.pow ι) = N := by rw [p.packs.pack_pow (by sites), pow_unit]
  have b : pack Φ (A.pow ι ⊔ X) = A ⊔ pack Φ X := by
    rw [p.packs.pack_sup (Indep.base (by sites)) (Indep.base (by sites)), p.packs.pack_pow (by sites), pow_unit]
  have i : Indep (N.pow ι) Φ := by sites
  have j : Indep (A.pow ι ⊔ X) Φ := by sites
  have e := p.excess_pack_eq_div_card i j
  rw [a, b, eq_div_iff pos.ne'] at e
  obtain ⟨lo, hi⟩ := h.rawHull_bounds_of_isLevel n u0 d.1
  have := (tight (isMinimiser (k.pow n) (by positivity) (A.pow ι ⊔ X)) u0 d
    (by rw [rawHull_pack p m (k.pow n) i j u0.le, a, b, ← e]; nlinarith)
    (by rw [rawHull_pack p m (k.pow n) i j (div_pos u0 d.1).le, a, b, ← e]; nlinarith)).1
  have v : exc N (A ⊔ pack Φ X) = exc N A * exc ⊤ (pack Φ X) := by simpa using congr(Sys.rank $(sys_mul oN oA (Class.top _) y)).symm
  rwa [show u * exc N A * (Nat.card ι - rk X) = u * exc (N.pow ι) (A.pow ι ⊔ X) by rw [← e, v, excess_of_ge₂ le_top, r]; simp; field_simp]

end SteinbergRankThree.Gauss.Sections
