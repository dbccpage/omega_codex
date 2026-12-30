import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Equidistribution
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Lin.Sub Filter Topology
variable {A Ω : Lin} [Tensor A] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ]

structure Legs (A Ω : Lin) [Tensor A] [Tensor Ω] where
  k : SubField A
  B : SubField Ω
  slow : SitedFieldEmbedding A Ω
  mem {ι : Type} [Finite ι] {X : A.Sub ι} : k X → B (slow X)

namespace Legs
variable (E : Legs A Ω)

structure Place where
  slow : Emb A Ω
  fast : Emb Ω Ω
  j : Site ↪ Site
  on_fast {ι : Type} [Finite ι] {X : Ω.Sub ι} {S} : On S X → On (j '' S) (fast X)
  on_slow {ι : Type} [Finite ι] {X : A.Sub ι} {S} : On Sᶜ X → On (j '' S)ᶜ (slow X)
  const {ι : Type} [Finite ι] {X : A.Sub ι} : E.k X → fast (E.slow X) = slow X

@[simps] def generic : E.Place := ⟨E.slow.toEmb, .id Ω, .refl _, by simp, by simpa using E.slow.on ·, fun _ => rfl⟩

variable {E}

abbrev Place.meet (P : E.Place) (Y : A.Sub ι) (C : Ω.Sub ι) := P.slow Y ⊓ P.fast C

def Flat (F : E.Place → Ω.Sub ι) (e : ℝ) : Prop := ∃ (κ : Type) (_ : Finite κ) (Y : A.Sub κ) (C : _) (f : Mat κ ι), E.B C ∧ (∀ P, F P = (P.meet Y C).map f) ∧
  ∀ P : E.Place, rk (P.meet Y C) ≤ rk (E.generic.meet Y C) + e

namespace Flat
variable {F G : E.Place → Ω.Sub ι} {e d : ℝ}

theorem mono (l : e ≤ d) : Flat F e → Flat F d | ⟨_, _, Y, C, f, c, a, b⟩ => ⟨_, _, Y, C, f, c, a, fun P => by linarith [b P]⟩

theorem fast {C : Ω.Sub ι} (c : E.B C) : Flat (E := E) (·.fast C) 0 := ⟨_, _, ⊤, C, 1, c, by simp, by simp⟩

theorem slow (Y : A.Sub ι) : Flat (E := E) (·.slow Y) 0 := ⟨_, _, Y, ⊤, 1, E.B.top, by simp, by simp⟩

theorem map (g : Mat ι κ) : Flat F e → Flat (F · |>.map g) e | ⟨_, _, Y, C, f, c, a, b⟩ => ⟨_, _, Y, C, g.comp f, c, by simp [a, Lin.Sub.map_map], b⟩

theorem sup : Flat F e → Flat G d → Flat (fun P => F P ⊔ G P) (e + d) := fun ⟨_, _, Y, C, f, c, a, b⟩ ⟨_, _, Y', C', f', c', a', b'⟩ => by
  have eq (P : E.Place) : P.meet (Y.prod Y') (C.prod C') = (P.meet Y C).prod (P.meet Y' C') := by ext; simp [and_and_and_comm]
  refine ⟨_, _, Y.prod Y', C.prod C', f.comp .fst + f'.comp .snd, E.B.prod c c', fun P => ?_, fun P => by simp only [eq, rk_prod]; linarith [b P, b' P]⟩
  simp only [eq, a, a']
  generalize P.meet Y C = U; generalize P.meet Y' C' = V
  ext; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map]
  exact ⟨fun ⟨_, ⟨u, x, p⟩, _, ⟨v, y, q⟩, e⟩ => ⟨Sum.elim u v, by simp [*]⟩, fun ⟨w, m, e⟩ => ⟨_, ⟨_, m.1, rfl⟩, _, ⟨_, m.2, rfl⟩, by simpa using e⟩⟩

theorem finsetSup {I : Type} (s : Finset I) {F : I → E.Place → Ω.Sub ι} (h : ∀ i, Flat (F i) e) : Flat (fun P => s.sup (F · P)) (s.card * e) := by
  induction s using Finset.cons_induction with
  | empty => simpa using slow (E := E) (⊥ : A.Sub ι)
  | cons i s _ k => simpa [add_mul, add_comm] using (h i).sup k

theorem under {a : Op Ω} (m : E.B a.graph) : Flat F e → Flat (fun P => Prime.under (a.map P.fast.toHom) (F P)) e := fun ⟨κ, _, Y, C, f, c, x, y⟩ => by
  let D : Ω.Sub (κ ⊕ ι) := C.comap .fst ⊓ inter fun i : ι => a.graph.comap (.pair ((Mat.pull fun _ => i).comp (f.comp .fst)) (.pull fun _ => .inr i))
  have mem (P : E.Place) (w) : w ∈ P.meet (Y.comap .fst) D ↔ w ∘ .inl ∈ P.meet Y C ∧ ∀ i, a.map P.fast.toHom (f.app (w ∘ .inl) i) = w (.inr i) := by
    simp [D, and_assoc, ← Op.graph_map, mem_graph_iff, Function.comp_def]
  have rank (P : E.Place) : rk (P.meet (Y.comap .fst) D) = rk (P.meet Y C) := by
    have := rk_exact .fst (P.meet (Y.comap .fst) D)
    rwa [bot_unique (a := P.meet (Y.comap .fst) D ⊓ Lin.Sub.comap .fst ⊥) fun w h => ?_, show Lin.Sub.map _ _ = P.meet Y C from SetLike.ext fun v => ?_, rk_bot, zero_add, eq_comm] at this
    · simp only [Lin.Sub.mem_map, mem]
      exact ⟨fun ⟨w, h, e⟩ => by simpa [← e, Function.comp_def] using h.1, fun h => ⟨Sum.elim v (a.map P.fast.toHom <| f.app v ·), ⟨h, fun _ => rfl⟩, by simp⟩⟩
    · obtain ⟨h, k⟩ := h
      have k : w ∘ .inl = 0 := by simpa [Function.comp_def] using k
      exact funext (Sum.rec (congrFun k) fun i => by simpa [k] using (((mem P w).1 h).2 i).symm)
  refine ⟨_, _, Y.comap .fst, D, .snd, E.B.inf (E.B.comap c) (E.B.inter fun _ => E.B.comap m), fun P => SetLike.ext fun v => ?_, by simpa only [rank]⟩
  simp only [mem_under, x, Lin.Sub.mem_map, mem]
  exact ⟨fun ⟨_, ⟨u, h, p⟩, q⟩ => ⟨Sum.elim u v, ⟨h, by simp [p, ← q]⟩, by simp⟩, fun ⟨w, h, e⟩ => ⟨_, ⟨_, h.1, rfl⟩, by simpa [← e, funext_iff] using h.2⟩⟩

theorem remainder {V Q q : A.Sub ι} {N} (v : E.k V) (c : E.k q) (l : q ≤ V) (n : E.B N) (le : N ≤ E.slow V) :
    Flat (fun P : E.Place => (P.fast N ⊔ P.slow Q) ⊓ P.slow q) (exc V Q - exc q Q) := by
  have rank (P : E.Place) : rk (P.meet (Q.comap (.fst - .snd)) ((E.slow q).prod N)) = rk q + rk N - exc (P.slow q ⊔ P.fast N) (P.slow Q) := by
    have e : ((P.slow q).prod (P.fast N)).map (.fst - .snd) = P.slow q ⊔ P.fast N := by
      ext; simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map]
      exact ⟨fun ⟨w, m, e⟩ => ⟨_, m.1, _, neg_mem m.2, by simpa [sub_eq_add_neg] using e⟩, fun ⟨u, x, v, y, e⟩ => ⟨Sum.elim u (-v), by simp [x, y, ← e, funext_iff]⟩⟩
    rw [← e, Place.meet, inf_comm, Hom.map_comap, Reduction.rk_inf_comap]; simp [P.const c, rk_prod]
  refine ⟨_, _, Q.comap (.fst - .snd), (E.slow q).prod N, .fst, E.B.prod (E.mem c) n, fun P => ?_, fun P => ?_⟩
  · ext u; simp only [mem_inf, Lin.Sub.mem_sup, Lin.Sub.mem_map, Hom.map_comap, Lax.map_prod, P.const c]
    exact ⟨fun ⟨⟨v, x, w, y, e⟩, m⟩ => ⟨Sum.elim u v, by simp [x, m]; simpa [← e, Pi.sub_def]⟩,
      fun ⟨w, ⟨x, y⟩, e⟩ => e ▸ ⟨⟨_, y.2, _, x, by simp⟩, y.1⟩⟩
  · rw [rank, rank]
    linarith [excess_mono₃ (le_sup_left (a := P.slow q) (b := P.fast N)) (le_refl (P.slow Q)), P.slow.excess_hom_eq q Q, E.generic.slow.excess_hom_eq V Q,
      excess_mono₃ (sup_le (a := E.generic.slow q) (b := E.generic.fast N) (c := E.generic.slow V) (E.slow.mono l) le) (le_refl (E.generic.slow Q))]
end Flat

namespace Place
variable (P : E.Place) {F G : E.Place → Ω.Sub ι} {e d : ℝ} {X : Ω.Sub ι}

def IsSpecial : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (Y : A.Sub ι) ⦃C⦄, E.B C → rk (E.generic.meet Y C) ≤ rk (P.meet Y C)

structure Spans (F : E.Place → Ω.Sub ι) (X : Ω.Sub ι) (e : ℝ) : Prop where
  flat : Flat F e
  le : exc (F E.generic) X ≤ e
  large : rk X ≤ rk (F P) + e

structure Extends (φ : Spec Ω Ω) : Prop where
  slow {ι : Type} [Finite ι] (Y : A.Sub ι) : φ (E.slow Y) = P.slow Y
  fast {ι : Type} [Finite ι] {C : Ω.Sub ι} : E.B C → φ C = P.fast C

variable {P} {φ ψ : Spec Ω Ω}

theorem IsSpecial.rk_le (h : P.IsSpecial) : Flat F e → rk (F P) ≤ rk (F E.generic) + e := fun ⟨_, _, Y, C, f, c, a, b⟩ => by
  have := h Y (E.B.inf c (E.B.comap (f := f) E.B.bot))
  simp only [meet, Hom.map_inf, Hom.map_comap, Lax.map_bot, ← inf_assoc] at this
  rw [a, a]; linarith [b P, rk_exact f (P.meet Y C), rk_exact f (E.generic.meet Y C)]

theorem IsSpecial.excess_le_of_spans (h : P.IsSpecial) (f : Flat F e) (g : P.Spans G X d) : exc (F P) (G P) ≤ exc (F E.generic) X + e + 3 * d := by
  have := excess_sup_le₂ (F E.generic) (G E.generic) X
  rw [exc] at this ⊢
  linarith [h.rk_le (f.sup g.1), g.2, g.3, rk_mono (le_sup_left (a := F E.generic ⊔ G E.generic) (b := X))]

theorem Extends.excess_le_of_extends (h : P.Extends φ) : Flat F e → exc (F P) (φ X) ≤ e + exc (F E.generic) X := fun ⟨_, _, Y, C, f, c, a, b⟩ => by
  have : φ (E.generic.meet Y C) ≤ P.meet Y C := (φ.inf_le ..).trans (inf_le_inf (h.slow Y).le (h.fast c).le)
  grw [excess_triangle₄ _ (φ (F E.generic)), φ.excess_spec_le, a P, a E.generic, ← φ.map_le, excess_map_le₃, excess_of_ge₂ this, φ.rk_eq, b P, add_sub_cancel_left]

theorem Extends.dist_le (h : P.Extends φ) (s : P.Spans F X e) : dist (F P) (φ X) ≤ 5 * e := by
  rw [dist_eq_excess_add_excess, excess_swap₂ (F P), φ.rk_eq]; linarith [h.excess_le_of_extends (X := X) s.1, s.2, s.3]

variable (all : ∀ ⦃ι : Type⦄ [Finite ι] (X : Ω.Sub ι), ∀ e > 0, ∃ F, P.Spans F X e)
include all

theorem Extends.unique (h : P.Extends φ) (k : P.Extends ψ) (X : Ω.Sub ι) : φ X = ψ X := eq_of_forall_dist_le fun e p =>
  (all X (e / 10) (by linarith)).elim fun F s => by linarith [h.dist_le s, k.dist_le s, dist_triangle_left (φ X) (ψ X) (F P)]

theorem IsSpecial.exists_extends [Complete Ω] (h : P.IsSpecial) : ∃ φ, P.Extends φ := by
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have this {ι : Type} [Finite ι] (X : Ω.Sub ι) : ∃ Y, rk Y = rk X ∧ (∀ {F e}, Flat F e → exc (F P) Y ≤ exc (F E.generic) X + e) ∧
      ∃ F : ℕ → _, (∀ n, P.Spans (F n) X (1 / (n + 1))) ∧ Tendsto (F · P) atTop (𝓝 Y) := by
    choose F s using fun n : ℕ => all X _ n.one_div_pos_of_nat
    obtain ⟨Y, l⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := (F · P)) _ (fun n m l => by
      rw [dist_eq_excess_add_excess]; linarith [h.excess_le_of_spans (s n).1 (s m), h.excess_le_of_spans (s m).1 (s n), (s n).2, (s m).2, Nat.one_div_le_one_div (α := ℝ) l]) (mul_zero (10 : ℝ) ▸ t.const_mul 10)
    have r := (continuous_rk.tendsto _).comp l
    refine ⟨Y, le_antisymm ?_ ?_, fun {G e} g => ?_, F, s, l⟩
    · simpa using le_of_tendsto_of_tendsto' r ((t.add t).const_add (rk X)) fun n => by
        have := (s n).2; rw [exc] at this; dsimp; linarith [h.rk_le (s n).1, rk_mono (le_sup_left (a := F n E.generic) (b := X))]
    · simpa using ge_of_tendsto' (r.add t) (s · |>.3)
    · simpa using le_of_tendsto_of_tendsto' (((by fun_prop : Continuous (exc (G P))).tendsto _).comp l) ((t.const_mul 3).const_add _) (h.excess_le_of_spans g <| s ·)
  choose φ rank le F s lim using @this
  have eq {ι : Type} [Finite ι] {G : E.Place → Ω.Sub ι} (g : Flat G 0) (r : rk (G E.generic) = rk (G P)) : φ (G E.generic) = G P :=
    (eq_of_le_of_rk_le (excess_eq_zero₂.1 (le_antisymm (by simpa using le (G E.generic) g) (exc_nonneg ..))) (by rw [rank, r])).symm
  refine ⟨⟨⟨φ, fun {ι} _ => by simpa using eq (.slow (⊤ : A.Sub ι)), fun {ι} _ => by simpa using eq (.slow (⊥ : A.Sub ι)), fun {ι κ} _ _ f X Y l => ?_⟩, rank⟩,
    fun Y => eq (.slow Y) (by simp), fun c => eq (.fast c) (by simp)⟩
  refine Lin.Sub.map_le_iff.1 (excess_eq_zero₂.1 (le_antisymm ?_ (exc_nonneg ..)))
  simpa using le_of_tendsto_of_tendsto' (((by fun_prop : Continuous fun U : Ω.Sub ι => exc (U.map f) (φ Y)).tendsto _).comp (lim X)) (t.add t) fun n => by
    dsimp; grw [le Y ((s X n).1.map f), ← Lin.Sub.map_le_iff.2 l, excess_map_le₃, (s X n).2]

end Place
end Legs
end FormsAsCovers.Summit.Prime
