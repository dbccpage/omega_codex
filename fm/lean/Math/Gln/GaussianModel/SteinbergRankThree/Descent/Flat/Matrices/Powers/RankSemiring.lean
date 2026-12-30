import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import Gln.GaussianModel.Foundations.Galois.LinearAlgebra

noncomputable section

namespace SteinbergRankThree.Descent.Matrices.Powers

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {β μ κ : Type} [Finite β] [Finite μ] [Finite κ] {S P R : Set Site} {r : ℝ}

structure Candidate (F : Lin) [Tensor F] (S P : Set Site) (κ : Type) [Finite κ] (r : ℝ) where
  {E : Lin}
  [tensor : Tensor E]
  σ : SitedFieldEmbedding F E
  X : E.Sub κ
  «on» : On (S ∪ P) X
  rk_eq : rk X = r

attribute [instance] Candidate.tensor

def source (g : β → Perm Site) (m : β → Mat μ κ) (X : E.Sub κ) : E.Sub μ := inter fun b => (perm (g b) X).comap (m b)

structure Form (R : Set Site) (f : Candidate F S P κ r → ℝ) where
  (β μ : Type)
  [finiteβ : Finite β]
  [finiteμ : Finite μ]
  g : β → Perm Site
  m : β → Mat μ κ
  Y : F.Sub μ
  size : ℝ
  apart (a b) : g a = g b ∨ Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))
  off (b) : On (g b '' S)ᶜ Y
  avoid : On Rᶜ Y
  fresh (b) : Disjoint R (g b '' (S ∪ P))
  eq (x : Candidate F S P κ r) : rk (source g m x.X) = size ∧ exc (source g m x.X) (x.σ Y) = f x

attribute [instance] Form.finiteβ Form.finiteμ

def IsRank (f : Candidate F S P κ r → ℝ) : Prop := ∀ R : Set Site, R.Countable → Nonempty (Form R f)

variable {f f' : Candidate F S P κ r → ℝ}

theorem isRank_nat (n : ℕ) : IsRank (n : Candidate F S P κ r → ℝ) := fun _ _ =>
  ⟨{ β := Empty, μ := Fin n, g := nofun, m := nofun, Y := ⊥, size := n, apart := nofun, off := nofun, avoid := Class.bot _, fresh := nofun,
     eq x := by rw [show source _ _ x.X = ⊤ by ext; simp [source]]; simp }⟩

theorem IsRank.exists_test (h : IsRank f) : ∃ (t : Test F S P κ) (c : ℝ), ∀ x, f x = c - t.val x.σ x.X := by
  classical
  obtain ⟨φ⟩ := h ∅ Set.countable_empty
  let M : Mat φ.μ (Set.range φ.g × φ.β × κ) := ⟨fun p => (if p.1.1 = φ.g p.2.1 then φ.m p.2.1 else 0).row p.2.2⟩
  refine ⟨⟨Set.range φ.g, φ.β, Subtype.val, φ.Y.map M, ?_, ?_⟩, φ.size - rk (φ.Y ⊓ ker M), fun x => ?_⟩
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ n; exact (φ.apart a b).resolve_left fun e => n (Subtype.ext e)
  · rw [Set.compl_iUnion]; exact Class.map _ (On.iInter fun ⟨_, b, e⟩ => e ▸ φ.off b)
  have app (v : φ.μ → x.E.M) (a b) : (fun k => M.app v (a, b, k)) = (if a.1 = φ.g b then φ.m b else 0).app v := rfl
  have e : source φ.g φ.m x.X = (copies Subtype.val (x.X.right φ.β)).comap M := by
    ext v
    simp only [source, copies, mem_inter, mem_comap, mem_pi, Lax.map_right, mem_right, app]
    exact ⟨fun h a b => by split <;> simp [*], fun h b => by simpa using h ⟨_, b, rfl⟩ b⟩
  have k := rk_exact M (x.σ φ.Y ⊓ source φ.g φ.m x.X)
  rw [← (φ.eq x).2, excess_eq_rank_sub_rank_inf₂, (φ.eq x).1, inf_comm, ← k, e, map_inf_comap, inf_assoc, ← comap_inf, inf_bot_eq, ← x.σ.rk_eq (_ ⊓ ker M)]
  simp only [Test.val, Hom.map_inf, Hom.map_comap, Hom.map_map, Lax.map_bot, inf_comm (copies _ _)]; ring

variable (s : S.Countable) (p : P.Countable)
include s p

theorem isRank_test (t : Test F S P κ) : ∃ c : ℝ, IsRank fun x : Candidate F S P κ r => c - t.val x.σ x.X := by
  refine ⟨Nat.card t.α * (Nat.card t.ι * r), fun R c => ?_⟩
  obtain ⟨U, u, o⟩ := exists_on t.Y
  obtain ⟨k, d⟩ := Site.exists_disjoint (u.union (Set.countable_iUnion fun a => (s.union p).image (t.g a))) c
  have im (a T) : ⇑(k * t.g a) '' T = k '' (t.g a '' T) := Set.image_comp k (t.g a) T
  refine ⟨⟨t.α × t.ι, _, fun b => k * t.g b.1, fun b => .pull (b.1, b.2, ·), perm k t.Y, Nat.card t.α * (Nat.card t.ι * r),
    fun a b => ?_, fun b => ?_, On.compl (On.image (On.inl o) k) d, fun b => ?_, fun x => ?_⟩⟩
  · exact (eq_or_ne a.1 b.1).imp (by simp +contextual) fun n => by simpa only [im] using (Set.disjoint_image_iff k.injective).2 (t.disjoint n)
  · rw [im, ← k.image_compl]; exact On.image (On.mono t.off (Set.compl_subset_compl.2 (Set.subset_iUnion (t.g · '' S) _))) k
  · rw [im]; exact d.mono_right (Set.image_mono fun _ h => .inr (Set.mem_iUnion.2 ⟨_, h⟩))
  · have := Fintype.ofFinite t.α
    have e : rk (copies t.g (x.X.right t.ι)) = Nat.card t.α * (Nat.card t.ι * r) := by simp [copies, x.rk_eq]
    rw [show source _ _ x.X = perm k (copies t.g (x.X.right t.ι)) by ext; simp [source, copies, perm_mul], x.σ.map_perm, Emb.excess_hom_eq, Emb.rk_eq, excess_eq_rank_sub_rank_inf₂, e]
    exact ⟨rfl, rfl⟩

theorem IsRank.combine (h : IsRank f) (h' : IsRank f') (op : ℝ → ℝ → ℝ)
    (H : ∀ (μ ν : Type) [Finite μ] [Finite ν] (Y : F.Sub μ) (Y' : F.Sub ν), ∃ (π γ γ' : Type) (_ : Finite π) (_ : Finite γ) (_ : Finite γ')
      (u : γ → Mat π μ) (v : γ' → Mat π ν) (Z : F.Sub π), (∀ C : Class F, C Y → C Y' → C Z) ∧
        ∀ (x : Candidate F S P κ r) {T} {A : x.E.Sub μ} {A' : x.E.Sub ν}, On T A → On T (x.σ Y) → On Tᶜ A' → On Tᶜ (x.σ Y') →
          letI C : x.E.Sub π := (inter fun a => comap (u a) A) ⊓ inter fun a => comap (v a) A'
          rk C = op (rk A) (rk A') ∧ exc C (x.σ Z) = op (exc A (x.σ Y)) (exc A' (x.σ Y'))) : IsRank fun x => op (f x) (f' x) := fun R c => by
  obtain ⟨φ⟩ := h R c
  obtain ⟨T, t, o, sub⟩ := Site.exists_large ((eventually_on φ.Y).and
    (Filter.eventually_all.2 fun b => Site.eventually_subset ((s.union p).image (φ.g b))))
  obtain ⟨ψ⟩ := h' _ (c.union t)
  obtain ⟨π, γ, γ', _, _, _, u, v, Z, mem, e⟩ := H _ _ φ.Y ψ.Y
  have d (b) := Set.disjoint_union_left.1 (ψ.fresh b)
  have o' : On Tᶜ ψ.Y := On.mono ψ.avoid (by simp)
  have l (g : Perm Site) : g '' S ⊆ g '' (S ∪ P) := Set.image_mono Set.subset_union_left
  refine ⟨⟨γ × φ.β ⊕ γ' × ψ.β, π, Sum.elim (φ.g ·.2) (ψ.g ·.2), Sum.elim (fun b => (φ.m b.2).comp (u b.1)) fun b => (ψ.m b.2).comp (v b.1), Z,
    op φ.size ψ.size, ?_, ?_, mem _ φ.avoid (On.mono ψ.avoid (by simp)), ?_, fun x => ?_⟩⟩
  · rintro (a | a) (b | b)
    exacts [φ.apart _ _, .inr ((d _).2.mono_left (sub _)), .inr ((d _).2.mono_left (sub _)).symm, ψ.apart _ _]
  · rintro (b | b)
    exacts [mem _ (φ.off _) (On.mono o' (Set.compl_subset_compl.2 ((l _).trans (sub _)))), mem _ (On.compl o ((d _).2.mono_right (l _)).symm) (ψ.off _)]
  · rintro (b | b); exacts [φ.fresh _, (d _).1]
  have k := e x (A := source φ.g φ.m x.X) (A' := source ψ.g ψ.m x.X) (Class.inter _ fun b => Class.comap _ (On.mono (On.image x.on _) (sub b))) (x.σ.on o)
    (Class.inter _ fun b => Class.comap _ (On.compl (On.image x.on _) (d b).2)) (x.σ.on o')
  simp only [φ.eq x, ψ.eq x] at k
  convert k using 3 <;> ext <;> simp [source]

variable (F κ r) in
def ranks : Subsemiring (Candidate F S P κ r → ℝ) where
  carrier := {f | IsRank f}
  zero_mem' := by simpa using isRank_nat 0
  one_mem' := by simpa using isRank_nat 1
  add_mem' h h' := IsRank.combine s p h h' (· + ·) fun μ ν _ _ Y Y' =>
    ⟨μ ⊕ ν, Unit, Unit, inferInstance, inferInstance, inferInstance, fun _ => .fst, fun _ => .snd, Y.prod Y', fun C => C.prod, fun x _ A A' _ _ _ _ => by
      rw [show (inter fun _ : Unit => comap .fst A) ⊓ (inter fun _ : Unit => comap .snd A') = A.prod A' by ext; simp]
      simp only [excess_eq_rank_sub_rank_inf₂, Lax.map_prod, show A.prod A' ⊓ (x.σ Y).prod (x.σ Y') = (A ⊓ x.σ Y).prod (A' ⊓ x.σ Y') from inf_inf_inf_comm .., rk_prod]
      exact ⟨trivial, by ring⟩⟩
  mul_mem' h h' := IsRank.combine s p h h' (· * ·) fun μ ν _ _ Y Y' =>
    ⟨μ × ν, ν, μ, inferInstance, inferInstance, inferInstance, fun k => .pull (·, k), fun k => .pull (k, ·), Y.left ν ⊔ Y'.right μ,
      fun C _ _ => by in_class, fun x _ A A' a y a' y' => ⟨rk_tens (On.indep_compl a a'), by
        rw [Hom.map_sup, Lax.map_left, Lax.map_right]; exact excess_tensor₂ a y a' y'⟩⟩

end SteinbergRankThree.Descent.Matrices.Powers
