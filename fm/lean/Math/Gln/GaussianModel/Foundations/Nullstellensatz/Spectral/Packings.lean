import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.SpectralFlag

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Filter Galois Equiv Lin.Sub

variable {K L N : Lin} [Sited K] [Sited L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {A : L.Sub ι} {X : L.Sub κ} {a Q : L.Sub Unit}

theorem eventually_conj (i : Indep A X) : ∀ᶠ g in far, ∃ k, perm k A = perm g A ∧ perm k X = X := by
  obtain ⟨S, T, s, t, d, a, x⟩ := i.exists_countable
  refine (eventually_disjoint (s.union t)).mono fun g h => (Site.exists_glue₂ s t g 1 d ?_).imp fun k e => ⟨On.congr a e.1, On.fixed x e.2⟩
  simpa using h.symm.mono (Set.image_mono Set.subset_union_left) Set.subset_union_right

theorem free_of_indep (Z : L.Sub μ) (h : ∀ (κ : Type) [Finite κ] (X : L.Sub κ), Indep Z X → rk (A.tens X) = rk A * rk X) : Free A := fun κ _ X i => by
  obtain ⟨g, j, k, e, f⟩ := ((eventually_indep X Z).and (eventually_conj i.symm)).exists
  rw [← (perm k).rk_eq, perm_tens, e, f, h _ _ j.symm, Emb.rk_eq]

theorem free_of_indep₂ {ν : Type} [Finite ν] (Y : L.Sub ν) (Z : L.Sub μ)
    (h : ∀ (κ : Type) [Finite κ] (X : L.Sub κ), Indep Y X → Indep Z X → rk (A.tens X) = rk A * rk X) : Free A :=
  free_of_indep (Y.prod Z) fun κ _ X i => h κ X (map_fst_prod Y Z ▸ (Apart X).map i) (map_snd_prod Y Z ▸ (Apart X).map i)

theorem loose_of_far (h : ∀ X, ∀ᶠ g in far, rk (X ⊓ perm g a) = rk a * rk X) : Loose a := fun X i => by
  obtain ⟨g, j, k, e, f⟩ := ((h X).and (eventually_conj i)).exists
  rw [← (perm k).rk_eq, Hom.map_inf, e, f, inf_comm, j]

theorem rk_pow_of_free (h : Free A) (i : Indep A Q) : rk (A ⊓ Q.pow ι) = rk A * rk Q := by rw [← tens_unit, rk_reindex, h i]

theorem rk_free_pow (h : Free Q) (i : Indep A Q) : rk (A ⊓ Q.pow ι) = rk A * rk Q := by
  rw [← tens_unit, rk_reindex, ← tens_comm, rk_reindex, h i.symm, mul_comm]

theorem loose (h : Free a) : Loose a := fun _ i => by simpa using rk_pow_of_free h i

theorem free_prod {B : L.Sub κ} (h : Free A) (k : Free B) : Free (A.prod B) := free_of_indep₂ A B fun μ _ X i j => by
  rw [rk_prod, add_mul, ← h i, ← k j, ← rk_prod, ← rk_reindex (sumProdDistrib ι κ μ)]
  congr 1; ext; simp [forall_and]; tauto

theorem free_inf_pow (h : Free A) (q : Free Q) (i : Indep A Q) : Free (A ⊓ Q.pow ι) := free_of_indep₂ A Q fun μ _ X j k => by
  rw [show (A ⊓ Q.pow ι).tens X = A.tens (X ⊓ Q.pow μ) by ext; simp [forall_and]; tauto, h (by indep), rk_free_pow q k.symm, rk_free_pow q i]; ring

theorem rk_map_tens {Y : L.Sub ι} {f : Mat ι μ} (h : Free A) (k : Free (A.map f)) (inj : A ⊓ ker f = ⊥) (l : Y ≤ A) (i : Indep A X) :
    rk ((Y.map f).tens X) = rk (Y.tens X) := by
  replace inj (x) (m : x ∈ A) (z : f.app x = 0) : x = 0 := inj.le ⟨m, z⟩
  have r {Y} (l : Y ≤ A) : rk ((Y.tens X).map (f.left κ)) = rk (Y.tens X) := rk_map_eq fun x m z => funext fun p =>
    congrFun (inj _ (l ((mem_tens.1 m).1 p.2)) (funext fun j => by simpa using congrFun z (j, p.2))) p.1
  have le (Y : L.Sub ι) : (Y.tens X).map (f.left κ) ≤ (Y.map f).tens X :=
    le_inf (by rw [left_map]; exact map_mono _ inf_le_left) (map_le_iff.2 (inf_le_right.trans (right_le_comap X f)))
  have e := eq_of_le_of_rk_le (le A) (by rw [r le_rfl, h i, k (by indep), rk_map_eq inj])
  rw [← r l]; congr 1
  refine (le Y).antisymm' fun y m => ?_
  obtain ⟨x, n, rfl⟩ := e.ge (tens_mono (map_mono f l) le_rfl m)
  refine ⟨x, mem_tens.2 ⟨fun j => ?_, (mem_tens.1 n).2⟩, rfl⟩
  obtain ⟨z, hz, q⟩ := (mem_tens.1 m).1 j
  rwa [sub_eq_zero.1 (inj _ (sub_mem ((mem_tens.1 n).1 j) (l hz)) (by simp [q]))]

structure FreePacking (Φ : L.Sub (ι ⊕ Unit)) : Prop extends IsPacking Φ where
  free : Free Φ
  base : Free (packBase Φ)
  fst : Free (Φ.map .fst)

namespace FreePacking
variable {Φ : L.Sub (ι ⊕ Unit)} (h : FreePacking Φ)
include h

theorem rk_graph (A : L.Sub ι) (i : Indep Φ X) : rk ((Φ ⊓ A.comap .fst).tens X) = rk ((A ⊓ (packBase Φ).pow ι).tens X) := by
  rw [← rk_map_tens h.free h.fst h.functional inf_le_left i, map_inf_comap, h.packs.map_fst, inf_comm]

theorem rk_pack (A : L.Sub ι) (i : Indep Φ X) : rk ((pack Φ A).tens X) = rk ((A ⊓ (packBase Φ).pow ι).tens X) :=
  (rk_map_tens h.free (by simp [h.target, Free]) h.injective inf_le_left i).trans (h.rk_graph A i)

theorem free_of {Y : L.Sub μ} (a : Free A) (i : Indep A Φ)
    (e : ∀ (κ : Type) [Finite κ] (X : L.Sub κ), Indep Φ X → rk (Y.tens X) = rk ((A ⊓ (packBase Φ).pow ι).tens X)) : Free Y :=
  free_of_indep₂ A Φ fun κ _ X j k => by
    have := k.symm.base.symm
    rw [e κ X k, free_inf_pow a h.base i.base (by indep)]; congr 1; simpa using (e Unit ⊤ (by simp)).symm

theorem free_pack (a : Free A) (i : Indep A Φ) : Free (pack Φ A) := h.free_of a i fun _ _ _ => h.rk_pack A

end FreePacking

structure Scalars (i : SitedFieldEmbedding K L) : Prop where
  packings : (⊤ : SubField K).HasPackings
  free {ι : Type} [Finite ι] (X : K.Sub ι) : Free (i X)

namespace Scalars
variable {i : SitedFieldEmbedding K L} (h : Scalars i)
include h

theorem freePacking {Φ : K.Sub (ι ⊕ Unit)} (p : IsPacking Φ) : FreePacking (i Φ) :=
  ⟨p.hom i.toHom, h.free _, by simpa using h.free (packBase Φ), by simpa using h.free (Φ.map .fst)⟩

theorem exists_packing (ι : Type) [Finite ι] [Nonempty ι] (X : L.Sub κ) (Y : L.Sub μ) :
    ∃ Φ : K.Sub (ι ⊕ Unit), IsPacking Φ ∧ Indep X (i Φ) ∧ Indep Y (i Φ) := by
  obtain ⟨Φ, p, -⟩ := h.packings ι
  obtain ⟨g, x, y⟩ := ((eventually_indep (i Φ) X).and (eventually_indep (i Φ) Y)).exists
  exact ⟨_, p.perm g, by simpa using x.symm, by simpa using y.symm⟩

theorem free_of_loose (l : Loose a) : Free a := fun κ _ X j => by
  obtain _ | _ := isEmpty_or_nonempty κ
  · simp [show X = ⊥ from le_bot_iff.1 fun x _ => Subsingleton.elim x 0, rk_bot]
  obtain ⟨Φ, p, x, y⟩ := h.exists_packing κ X a
  replace p := h.freePacking p
  have x' := x.base; have y' := y.base
  have e := p.rk_pack X y.symm
  have r := p.rk_pack X (X := (⊤ : L.Sub Unit)) (by simp)
  simp [rk_free_pow p.base x'] at r
  rw [← rk_reindex (prodPUnit _), tens_unit, pow_unit, inf_comm, l ((Apart a).pack y.symm j.symm).symm, r, ← tens_comm, rk_reindex,
    show a.tens (X ⊓ (packBase (i Φ)).pow κ) = a.tens X ⊓ (packBase (i Φ)).pow _ by ext; simp [forall_and, and_assoc],
    rk_free_pow p.base (by indep), ← mul_assoc] at e
  exact (mul_right_cancel₀ (mt rk_eq_zero.1 p.base_ne_bot) e).symm

theorem good [Sited N] {φ : Lax L N} (g : Good φ) : ∃ j : SitedFieldEmbedding K N, Scalars j ∧ ∀ {ι : Type} [Finite ι] (X : K.Sub ι), j X = φ (i X) := by
  obtain ⟨j, e⟩ := exists_emb_of_sup (fun X => φ (i X)) (fun X => by simp [g.rk_eq (h.free X)]) (fun l => φ.le_comap (i.le_comap l))
    fun X Y => by simpa using g.map_sup (h.free X) (h.free Y) (by simpa using h.free (X ⊔ Y)) (by simpa using h.free (X ⊓ Y))
  exact ⟨⟨j, by simp [e, g.map_perm]⟩, ⟨h.packings, fun X => by simpa [e] using g.free (h.free X)⟩, e⟩

theorem map_pack [Tensor N] {φ : Lax L N} (g : Good φ) {Φ : K.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (a : Free A) (d : Indep A (i Φ)) :
    IsPacking (φ (i Φ)) ∧ Indep (φ A) (φ (i Φ)) ∧ φ (pack (i Φ) A) = pack (φ (i Φ)) (φ A) := by
  obtain ⟨j, -, e⟩ := h.good g
  have q : IsPacking (φ (i Φ)) := e Φ ▸ p.hom j.toHom
  have d' : Indep (φ A) (φ (i Φ)) := d.imp fun _ => .imp g.on g.on
  replace p := h.freePacking p; generalize i Φ = Φ at *
  have r : rk (Φ ⊓ A.comap .fst) = rk A * rk (packBase Φ) := by
    simpa [rk_free_pow p.base d.base] using p.rk_graph A (X := (⊤ : L.Sub Unit)) (by simp)
  have l : φ (Φ ⊓ A.comap .fst) ≤ φ Φ ⊓ (φ A).comap .fst := le_inf (φ.mono inf_le_left) (φ.le_comap inf_le_right)
  have s : rk ((φ (Φ ⊓ A.comap .fst)).map .snd) = rk (Φ ⊓ A.comap .fst) :=
    (rk_map_eq fun x m z => q.injective.le ⟨(l m).1, z⟩).trans (g.rk_eq (p.free_of a d fun _ _ _ => p.rk_graph A))
  refine ⟨q, d', (eq_of_le_of_rk_le (φ.map_le ..) ?_).symm.trans (eq_of_le_of_rk_le (map_mono _ l) ?_)⟩
  · rw [s, g.rk_eq (p.free_pack a d)]; exact rk_map_le ..
  · rw [s, r, q.rk_pack d', g.rk_eq a, p.rk_base]; rfl

end Scalars
end GaussianFoundations.Nullstellensatz.Spectrum
