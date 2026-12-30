import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Lin.Sub

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {N A B C R K Q Q' N' A' N₁ A₁ : Ω.Sub Unit} {c δ ε κ b : ℝ}

theorem dist_inf_le_of_le (l : C ≤ N) (A B) : dist (C ⊓ A) (C ⊓ B) ≤ dist (N ⊓ A) (N ⊓ B) := by
  simpa [← inf_assoc, inf_eq_left.2 l] using dist_inf_inf C (N ⊓ A) C (N ⊓ B)

theorem excess_le_add_dist₃ (l : C ≤ N) (A B) : exc C A ≤ exc C B + dist (N ⊓ B) (N ⊓ A) := by
  grw [excess_le_add_inf₂ C A B, ← excess_le_dist₂, inf_le_inf_right B l, excess_inf_right_of_le₂ inf_le_left]

theorem exists_relations (o : (sys N A).Over k F) (e0 : 0 < ε) (e1 : ε ≤ 1) (k0 : 0 < κ) (few : (sys N A).hull k (κ / ε) < (1 + ε) * κ) :
    ∃ K, k K ∧ K ≤ N ∧ exc N K ≤ (1 + ε) * κ * exc N A ∧ exc K A ≤ 2 * ε * exc N A := by
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 o
  rw [Sys.hull_sys, div_lt_iff₀ r] at few
  obtain ⟨K, c, l, few⟩ : ∃ K, k K ∧ K ≤ N ∧ exc N K + κ / ε * exc K A < (1 + ε) * κ * exc N A := by
    by_contra! no; exact few.not_ge (le_unnormalisedHull_of_le n (by positivity) no)
  refine ⟨K, c, l, (le_add_of_nonneg_right (mul_nonneg (by positivity) (exc_nonneg ..))).trans few.le, ?_⟩
  have := (le_add_of_nonneg_left (exc_nonneg N K)).trans few.le
  field_simp at this
  nlinarith [mul_pos e0 r]

variable (k) in
def Link (N A R B : Ω.Sub Unit) (c δ : ℝ) : Prop := ∃ (C : _) (f : Ω.Map Unit Unit), k C ∧ k.HasMap f ∧ C ≤ N ∧ C ≤ f.preimage R ∧
  Disjoint C f.ker ∧ c ≤ rk C ∧ dist (C ⊓ A) (C ⊓ f.preimage B) ≤ δ

theorem Link.of_image {u : Ω.Map Unit Unit} (h : Link k N A (u.image R) (u.image B) c δ) (m : k.HasMap u) (b : Function.Bijective u) :
    Link k N A R B c δ := by
  obtain ⟨C, f, c, o, h⟩ := h
  exact ⟨C, (u.inv b).comp f, c, (m.inv b).comp o, by simpa only [Lin.Map.ker, Lin.Map.preimage_comp, Lin.Map.preimage_inv, Lin.Map.image_bot] using h⟩

variable [Complete Ω] (rich : k.Rich)
include rich

theorem exists_congruent (n : k N₁) (r : k R) (o : k K) (l : N₁ ≤ N) (l' : R ≤ N) : ∃ (C : _) (f : Ω.Map Unit Unit), k C ∧ k.HasMap f ∧ C ≤ N₁ ∧
    C ≤ f.preimage R ∧ Disjoint C f.ker ∧ exc N₁ K + exc R K - exc N K ≤ rk C ∧ ∀ A, f.preimage (A ⊔ K) = A ⊔ K := by
  obtain ⟨R₀, r₀, le, z, sum, -⟩ := rich.exists_compl_in (le_baseConstantPart o) r
  obtain ⟨W, w, le', i⟩ := rich.exists_common_compl_ge (Y := fun _ : Unit => K) (fun _ => le_baseConstantPart o) (by simp) r₀ fun _ => z
  obtain ⟨C, c, sub, d, -, rank⟩ := rich.exists_compl_in (le_baseConstantPart o) (Class.inf _ n (Class.sup _ r o))
  replace i := (i ()).symm
  refine ⟨C, projAlong i, c, hasMap_projAlong i w o, sub.trans inf_le_left, ?_, by rwa [ker_projAlong, disjoint_comm, disjoint_iff], ?_, fun A => ?_⟩
  · have : R ≤ R₀ ⊔ K := sum.ge.trans (sup_le (inf_le_left.trans le_sup_right) le_sup_left)
    grw [← Lin.Map.image_le_iff, image_projAlong, sub.trans inf_le_right, ← le, this]
    simp [sup_inf_assoc_of_le _ le', i.symm.inf_eq_bot]
  · have := excess_sup_eq_add₅ N₁ K R ▸ excess_mono₃ (sup_le l l') (le_refl K)
    rw [rank, excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_assoc, inf_of_le_right (le_sup_right (b := K)), sup_comm]
    linarith [excess_eq_rank_sub_rank_inf₂ N₁ K, excess_eq_rank_sub_rank_inf₂ N₁ (K ⊔ R)]
  · ext x
    have m : x - projAlong i x ∈ A ⊔ K := le_sup_right (a := A) (sub_projAlong_mem i x)
    exact Lin.Map.mem_preimage.trans ⟨fun h => by simpa using add_mem m h, fun h => by simpa using sub_mem h m⟩

theorem exists_embedding {f : Ω.Map Unit Unit} (o : k.HasMap f) (c : k C) (q : k Q) (r : k R) (l : C ≤ Q) (into : C ≤ f.preimage R) (d : Disjoint C f.ker)
    (small : rk Q + rk R ≤ 1) : ∃ g : Ω.Map Unit Unit, k.HasMap g ∧ Disjoint Q g.ker ∧ ∀ X ≤ Q, g.image X ⊓ R = f.image (C ⊓ X) := by
  obtain ⟨C', c', i⟩ := rich.exists_isCompl (le_baseConstantPart c)
  obtain ⟨Q', q', j⟩ := rich.exists_isCompl (le_baseConstantPart q)
  obtain ⟨R', r', m⟩ := rich.exists_isCompl (le_baseConstantPart r)
  have a := rk_add_of_isCompl j
  have b := rk_add_of_isCompl m
  simp only [Nat.card_unique, Nat.cast_one] at a b
  obtain ⟨E, e, le, rank, -⟩ := rich.exists_general (Y := Empty.elim) (t := 1 - rk (C ⊔ Q')) nofun r'
    (by simpa using rk_mono (le_top (a := C ⊔ Q'))) (by linarith [rk_mono (le_sup_right (a := C) (b := Q'))])
  obtain ⟨h, o', ker, rfl⟩ := rich.exists_map (Class.sup _ c q') e (by simp [rank])
  let g := f.comp (projAlong i) + h
  have same {x} (m : x ∈ C) : g x = f x := by simpa [g, (projAlong_eq_self i).2 m] using ker.ge (le_sup_left (b := Q') m)
  have mem {x} (a : x ∈ Q) (b : g x ∈ R) : x ∈ C := by
    have : h x ∈ R ⊓ R' := mem_inf.2 ⟨by simpa [g] using sub_mem b (Lin.Map.mem_preimage.1 (into (projAlong_mem i x))), le (by simp)⟩
    have : x ∈ (C ⊔ Q') ⊓ Q := mem_inf.2 ⟨ker.le (Lin.Map.mem_preimage.2 (m.inf_eq_bot ▸ this)), a⟩
    rwa [sup_inf_assoc_of_le _ l, j.symm.inf_eq_bot, sup_bot_eq] at this
  refine ⟨g, (o.comp (hasMap_projAlong i c c')).add o', disjoint_iff_inf_le.2 fun x h => ?_, fun X l => ?_⟩
  · obtain ⟨a, b⟩ : x ∈ Q ∧ g x = 0 := by simpa using h
    have := mem a (b ▸ zero_mem _)
    exact d.le_bot (by simpa [← same this, b])
  · ext y
    simp only [mem_inf, Lin.Map.mem_image]
    constructor
    · rintro ⟨⟨x, a, rfl⟩, b⟩; exact ⟨x, ⟨mem (l a) b, a⟩, (same (mem (l a) b)).symm⟩
    · rintro ⟨x, ⟨a, b⟩, rfl⟩; exact ⟨⟨x, b, same a⟩, Lin.Map.mem_preimage.1 (into a)⟩

theorem exists_auto_mul {X : Sys Ω} (q : k Q) (q' : k Q') (r : rk Q = rk Q') (e : sys N A = X * sys Q ⊥) :
    ∃ u : Ω.Map Unit Unit, k.HasMap u ∧ Function.Bijective u ∧ sys (u.image N) (u.image A) = X * sys Q' ⊥ := by
  obtain ⟨u, o, b, rfl, -⟩ := rich.exists_auto q q' r
  obtain ⟨S, s, ou, oq⟩ := Site.exists_large ((eventually_on u.graph).and (eventually_on Q))
  obtain ⟨N', A', T, -, d, n, a, rfl⟩ := X.exists_off s
  have fix {Y : Ω.Sub Unit} (y : On T Y) : u.image Y = Y := by rw [Maass.Adic.image_of_indep (On.indep ou y d), u.surjective_iff.1 b.2, top_inf_eq]
  rw [sys_mul_of_disjoint d.symm n a oq (Class.bot _)] at e
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  refine ⟨Hom.onMap (perm g).toHom u, by rw [Class.HasMap, ← Hom.map_graph]; exact k.perm_mem g o, Hom.onMap_bijective _ b, ?_⟩
  rw [← Hom.map_image, ← Hom.map_image, sys_perm, sys_mul_of_disjoint d.symm n a (Class.HasMap.image ou oq) (Class.bot _), sup_bot_eq, fix a]
  conv_rhs => rw [← fix n, ← u.image_inf_preimage, u.preimage_image, u.injective_iff.1 b.1, sup_bot_eq]

theorem link_of_incl {X Y Z : Sys Ω} (i : Sys.Incl k ε X Z) (j : Sys.Incl k ε Y Z) (x : X.Over k F) (y : Y.Over k F) (z : Z.Over k F) (e0 : 0 < ε)
    (e1 : ε ≤ 1 / 4) (k0 : 0 < κ) (b0 : 0 ≤ b) (b1 : b ≤ 1) (few : Z.hull k (κ / ε) < (1 + ε) * κ) (many : (b - ε) * κ ≤ X.hull k κ)
    (full : (1 - ε) * κ ≤ Y.hull k κ) : ∃ q ∈ Set.Ioc (0 : ℝ) 1, ∀ {Q N A R K B}, k Q → rk Q = q → sys N A = Y * sys Q ⊥ → k R → k K → K ⊔ R = N →
      exc K A ≤ 2 * ε * exc N A → dist (N ⊓ B) (N ⊓ A) ≤ ε * exc N A → ∃ P N₁ A₁, k P ∧ P ≠ ⊥ ∧ sys N₁ A₁ = X * sys P ⊥ ∧
        |exc N₁ A₁ - exc N A| ≤ 6 * ε * exc N A ∧ Link k N₁ A₁ R B ((b - 50 * ε) * κ * exc N A) (30 * ε * exc N A) := by
  obtain ⟨Q₀, N₀, A₀, N, A, q₀, z₀, eq₀, rfl, h⟩ := j
  refine ⟨rk Q₀, ⟨by simpa using (Sys.over_const (F := F) q₀ z₀).pos, by simpa using (sys Q₀ ⊥).size_le_one⟩, fun {Q N₂ A₂ R K' B} q rank eq r o sum rel move => ?_⟩
  wlog same : Q = Q₀ generalizing Q N₂ A₂ R K' B
  · obtain ⟨u, m, b, eq'⟩ := exists_auto_mul rich q q₀ rank eq
    have s : exc (u.image N₂) (u.image A₂) = exc N₂ A₂ := by rw [← Sys.rank_sys, ← Sys.rank_sys, eq, eq']; simp [rank]
    have inf X : u.image N₂ ⊓ u.image X = u.image (N₂ ⊓ X) := by simp only [← u.preimage_inv _ b, Lin.Map.preimage_inf]
    obtain ⟨P, N₁, A₁, p, p0, eq, near, l⟩ := this (B := u.image B) q₀ rfl eq' (m.image r) (m.image o) (by rw [← u.image_sup, sum])
      (s ▸ (u.excess_image_le₄ ..).trans rel) (by rw [s, inf, inf]; exact (u.dist_image_le ..).trans move) rfl
    exact ⟨P, N₁, A₁, p, p0, eq, s ▸ near, s ▸ l.of_image m b⟩
  subst same
  obtain ⟨N', A', same, l₂, d₂, g₂⟩ : ∃ N' A', sys N A = sys N' A' ∧ N₂ ≤ N' ∧ dist (N₂ ⊓ A₂) (N₂ ⊓ A') ≤ ε * exc N' A' ∧ exc N' (N₂ ⊔ A') ≤ ε * exc N' A' := by
    obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (eq₀.trans eq.symm)
    refine ⟨perm g N, perm g A, by simp, ?_⟩
    rw [← Hom.map_inf, ← Hom.map_inf, ← Hom.map_sup]
    simpa [-Hom.map_inf, -Hom.map_sup] using h
  rw [same] at i z few
  clear same h
  obtain ⟨P, N₁, A₁, p, p0, eq₁, l₁, d₁, g₁⟩ := Sys.incl_sys_iff.1 i
  obtain ⟨K, c, -, corank, small⟩ := exists_relations z e0 (by linarith) k0 few
  obtain ⟨-, -, r0⟩ := Sys.over_sys.1 z
  have near {N A} (l : N ≤ N') (d : dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N' A') (g : exc N' (N ⊔ A') ≤ ε * exc N' A') :
      (1 - 2 * ε) * exc N' A' ≤ exc N A ∧ exc N A ≤ (1 + ε) * exc N' A' := by
    rw [sup_comm, exc_sup_eq_sub_of_le l] at g
    constructor <;> linarith [excess_le_add_dist₃ (le_refl N) A A', excess_le_add_dist₃ (le_refl N) A' A, dist_comm (N ⊓ A) (N ⊓ A'), excess_mono₃ l (le_refl A')]
  obtain ⟨lo₁, hi₁⟩ := near l₁ d₁ g₁
  obtain ⟨lo₂, hi₂⟩ := near l₂ d₂ g₂
  have pos := mul_pos e0 r0
  have half : ε * exc N' A' ≤ 2 * ε * exc N₂ A₂ := by grw [← lo₂]; nlinarith only [pos, e1]
  have twice {r} (h : r ≤ (1 + ε) * exc N' A') : ε * r ≤ 3 / 2 * ε * exc N' A' := by grw [h]; nlinarith only [pos, e1]
  obtain ⟨lk, lr⟩ := sup_le_iff.1 sum.le
  replace small : exc (K ⊔ K') A' ≤ 6 * ε * exc N' A' := by grw [excess_sup_le₂, excess_le_add_dist₃ lk A' A₂]; linarith [twice hi₂]
  have count {X P N A c} (x : Sys.Over X k F) (p : k P) (p0 : P ≠ ⊥) (eq : sys N A = X * sys P ⊥) (d : dist (N ⊓ A) (N ⊓ A') ≤ ε * exc N' A')
      (h : c ≤ X.hull k κ) : c * exc N A ≤ exc N (K ⊔ K') + 7 * κ * ε * exc N' A' := by
    obtain ⟨n, -, r⟩ := Sys.over_sys.1 (eq ▸ x.mul (Sys.over_const p p0))
    rw [← Sys.hull_mul_const rich x.source (Sys.over_const p p0) k0.le, ← eq, Sys.hull_sys, le_div_iff₀ r] at h
    grw [h, unnormalisedHull_le_add_inf n k0.le A A', rawHull_le k0.le (Class.sup _ ‹k K› o), small, ← excess_inf_right_of_le₂ inf_le_left, excess_le_dist₂ (N ⊓ A'), dist_comm, d]
    linarith
  obtain ⟨C, f, cc, m, le, into, d, big, fix⟩ := exists_congruent rich (Sys.over_sys.1 (eq₁ ▸ x.mul (Sys.over_const p p0))).1 r (Class.sup _ c o) l₁ (lr.trans l₂)
  refine ⟨P, N₁, A₁, p, p0, eq₁, abs_le.2 ⟨by linarith, by linarith⟩, C, f, cc, m, le, into, d, ?_, ?_⟩
  · have h₁ : exc N₂ (K ⊔ K') ≤ exc R (K ⊔ K') := by grw [← sum, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, zero_add]
    have h₂ : b * (exc N₂ A₂ - exc N₁ A₁) ≤ 1 * (3 * (ε * exc N' A')) := mul_le_mul_of_nonneg b1 (by linarith) b0 (by linarith)
    have h₃ : (b - 50 * ε) * exc N₂ A₂ ≤ (b - ε) * exc N₁ A₁ + (1 - ε) * exc N₂ A₂ - (1 + 15 * ε) * exc N' A' := by linarith [twice hi₁, twice hi₂]
    linarith [count x p p0 eq₁ d₁ many, count y q z₀ eq d₂ full, excess_mono₃ (le_refl N') (le_sup_left (a := K) (b := K')), mul_le_mul_of_nonneg_left h₃ k0.le]
  · have h₁ : dist A' (A' ⊔ (K ⊔ K')) ≤ 6 * ε * exc N' A' := by rwa [dist_of_le le_sup_left, sup_comm A']
    have h₂ : dist A' (f.preimage A') ≤ 12 * ε * exc N' A' := by
      linarith [dist_triangle_right A' (f.preimage A') (A' ⊔ (K ⊔ K')), (congrArg _ (fix A')).ge.trans (f.dist_preimage_le A' _)]
    have h₃ := (dist_inf_le_of_le (into.trans (f.preimage_mono lr)) (f.preimage B) (f.preimage A'))
    grw [← f.preimage_inf, ← f.preimage_inf, f.dist_preimage_le, dist_triangle (N₂ ⊓ B) (N₂ ⊓ A₂), dist_comm] at h₃
    grw [dist_triangle4 _ (C ⊓ A') (C ⊓ f.preimage A'), h₃, dist_inf_le_of_le le A₁, dist_inf_inf C, dist_self]
    linarith

end SteinbergRankThree.Descent.Walls
