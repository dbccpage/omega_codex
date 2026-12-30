import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.Sections
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Dense.HullsFromSections

namespace SteinbergRankThree.Descent.Copy

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

theorem mul_le_excess_top_sup_pair {Ω : Lin} [Tensor Ω] {S P Q : Set Site} {Y C D K L : Ω.Sub Unit} {δ η : ℝ} (y : On S Y) (c : On (S ∪ P) C) (d : On (S ∪ Q) D)
    (k : On P K) (l : On Q L) (_ : Disjoint P S) (_ : Disjoint Q S) (_ : Disjoint P Q) (a : exc C (Y ⊔ K) ≤ δ * exc ⊤ K)
    (b : exc D (Y ⊔ L) ≤ η * exc ⊤ L) : exc ⊤ K * exc ⊤ L * (exc ⊤ Y - δ - η) ≤ exc ⊤ (C ⊔ D ⊔ (K ⊔ L)) := by
  have e : exc ⊤ (C ⊔ D ⊔ (Y ⊔ K ⊔ L)) ≤ exc ⊤ (C ⊔ D ⊔ (K ⊔ L)) := excess_mono₃ le_rfl (by order)
  have f := excess_sup_sup C D (Y ⊔ K ⊔ L) (Y ⊔ L ⊔ K)
  rw [excess_top_sup_eq_sub₂, exc_sup_eq_mul (Class.top _) (by sites) l, exc_sup_eq_mul (X := ⊤) (Y := Y) (Class.top _) (by sites) k] at e
  rw [exc_sup_eq_mul (X := C) (by sites) (by sites) l, exc_sup_eq_mul (X := D) (by sites) (by sites) k, sup_right_comm Y L, sup_idem] at f
  linarith [mul_le_mul_of_nonneg_left a (exc_nonneg ⊤ L), mul_le_mul_of_nonneg_left b (exc_nonneg ⊤ K)]

variable {G : HaarGroup} {A : Base G} {B N : A.Over} {Y : B.Ω.Sub Unit} {S : Set Site} {P : ℕ → Set Site} {C : ℕ → B.k.Sub Unit}
  {C' : ℕ → N.k.Sub Unit}

theorem Probes.exists_limit (σ : Probes B Y S P C) (o : ∀ n, On (S ∪ P n) (C' n)) (r : ∀ n, rk (C' n) = rk (C n))
    (h : ∀ i j K, A.v.field K → On Sᶜ K → rk (N.const (C' i ⊔ C' j) ⊔ N.incl.fn.emb K) ≤ rk (B.const (C i ⊔ C j) ⊔ B.incl.fn.emb K)) :
    ∃ Y', N.v.field Y' ∧ On S Y' ∧ exc ⊤ Y' = exc ⊤ Y ∧ ∀ n, ∃ O K, A.v.field K ∧ Probe A.v.const (P n) (2⁻¹ ^ n) O K ∧
      letI φ := B.incl.fn.emb; letI ψ := N.incl.fn.emb
      φ O ≤ B.const (C n) ∧ Sections (2⁻¹ ^ n) (φ O) (φ K) Y (B.const (C n)) ∧ Sections (2⁻¹ ^ n) (ψ O) (ψ K) Y' (N.const (C' n)) := by
  choose O K k p le s using σ.probe
  have q (E : A.Over) n := Probe.map (B := A.self) (p n) (k n) E.incl
  have ρ (E : A.Over) n := excess_top_fn_emb _ E.incl (k n)
  have τ (E : A.Over) n := excess_top_fn_emb _ E.incl (A.v.const_le (p n).const)
  have c n := N.const_eq.ge (N.const.range_self (C' n))
  have many n : exc ⊤ (N.const (C' n)) ≤ exc ⊤ (N.incl.fn.emb (O n)) * (exc ⊤ Y + 2⁻¹ ^ n) := by
    rw [τ, ← τ B]; exact (s n).many.trans_eq' (by simp [exc, r])
  obtain ⟨Y', y, oy, e, near⟩ := Copy.exists_limit N.v.rich N.v.const_le N.v.field_le_overfield_const (y := exc ⊤ Y) σ.countable
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)) σ.pairwise σ.countable_P σ.disjoint
    (fun n => N.incl.fn.field (k n)) (fun n => N.v.const_le (c n)) (fun n => (q N n).on_K) (fun n => N.const.on (o n)) (fun n => (q N n).pos)
    (fun n => le_of_mul_le_mul_left (by linarith [(q N n).excess_top_mul_excess_sup_le (c n), mul_le_mul_of_nonneg_left (many n) (q N n).pos.le]) (q N n).size_pos)
    fun i j n => by
      have a := mul_le_excess_top_sup_pair σ.on (B.const.on (σ.on_C i)) (B.const.on (σ.on_C j)) (q B i).on_K (q B j).on_K (σ.disjoint i) (σ.disjoint j)
        (σ.pairwise n) (s i).near (s j).near
      have b := h i j _ (Class.sup _ (k i) (k j)) (Class.sup _ (On.compl (p i).on_K (σ.disjoint i).symm) (On.compl (p j).on_K (σ.disjoint j).symm))
      rw [N.const.map_sup, B.const.map_sup, N.incl.fn.emb.map_sup (k i) (k j), B.incl.fn.emb.map_sup (k i) (k j)] at b
      simp only [ρ] at a ⊢
      exact a.trans (by simpa only [exc, top_sup_eq, rk_top, sub_le_sub_iff_left] using b)
  exact ⟨Y', y, oy, e, fun n => ⟨_, _, k n, p n, le n, s n, e ▸ many n, near n⟩⟩

end SteinbergRankThree.Descent.Copy
