import Gln.GaussianModel.Varieties.Pascal.LimitOfLines
import Gln.GaussianModel.Varieties.Pascal.Basic
import Gln.GaussianModel.Cohomology.Rank.Uniqueness

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology GaussianCohomology
open Ground (relRank toMap Ops)
open Maass (ulim HasLim)
open GaussianFoundations.Sheaf (box)

variable {Ω Ω' : Lin} {α β J C : Type} [Fintype α] [Fintype β] [Finite J] {ε : ℝ}

theorem disjoint_legs : Pairwise fun i j : Site => Disjoint (Set.range (part i)) (.range (part j)) := fun _ _ n => disjoint_part ((Option.some_injective _).ne n)

def idem (X Y : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := X.comap .snd ⊓ Y.comap (.fst - .snd)

@[simp] theorem rel_idem {X Y : Ω.Sub Unit} {x y} : (idem X Y).Rel x y ↔ y ∈ X ∧ x - y ∈ Y := by simp [idem, Lin.Sub.Rel]

theorem idem_eq (X Y : Ω.Sub Unit) : idem X Y = (X.prod Y).map (.pair (.fst + .snd) .fst) := rel_ext fun x y => by
  rw [rel_idem, Lin.Sub.Rel, Lin.Sub.mem_map]
  exact ⟨fun h => ⟨Sum.elim y (x - y), mem_prod.2 h, by simp [-Pi.sub_apply]⟩, fun ⟨w, m, e⟩ => by simp [Sum.elim_eq_iff] at e; simpa [← e.1, ← e.2] using m⟩

theorem map_of_idem (X Y : Ω.Sub Unit) : (idem X Y).map .snd = X ∧ (idem X Y).map (.fst - .snd) = Y :=
  ⟨(map_le_iff.2 inf_le_left).antisymm fun x m => Lin.Sub.mem_map.2 ⟨Sum.elim x x, rel_idem.2 (by simpa), by simp⟩,
    (map_le_iff.2 inf_le_right).antisymm fun x m => Lin.Sub.mem_map.2 ⟨Sum.elim x 0, rel_idem.2 (by simpa), by simp [← Pi.zero_def]⟩⟩

theorem graph_eq_idem {e f : Ω.Map Unit Unit} (h : f * e = e) (k : e * f = f) : e.graph = idem (1 - f).ker e.ker := rel_ext fun x y => by
  have a := DFunLike.congr_fun h; have b := DFunLike.congr_fun k
  simp [sub_eq_zero] at a b ⊢; grind

def solutions (A : α → β → Ω.Sub (Unit ⊕ Unit)) : Ω.Sub (α ⊕ α × β) :=
  inter (fun p : α × β => (A p.1 p.2).comap (.pull (Sum.map (fun _ => p.1) fun _ => p))) ⊓ ker ((Mat.sumFst α).comp .snd)

theorem mem_solutions {A : α → β → Ω.Sub _} {x} :
    x ∈ solutions A ↔ (∀ p q, (A p q).Rel (fun _ => x (.inl p)) fun _ => x (.inr (p, q))) ∧ ∀ q, ∑ p, x (.inr (p, q)) = 0 := by
  have (p : α) (q : β) : (fun i : Unit ⊕ Unit => x (i.map (fun _ => p) fun _ => (p, q))) = Sum.elim (fun _ => x (.inl p)) fun _ => x (.inr (p, q)) := by ext (_ | _) <;> rfl
  simp [solutions, funext_iff, this, Lin.Sub.Rel]

theorem solutions_mem {P : Class Ω} {A : α → β → _} (h : ∀ p q, P (A p q)) : P (solutions A) := P.inf (P.inter fun _ => P.comap (h ..)) (P.comap P.bot)

open Classical in
def reader (A : Matrix α β (J ⊕ C)) : Mat (α ⊕ α × β) ((α × β) × J × Bool) :=
  (Mat.pull fun i => if A i.1.1 i.1.2 = .inl i.2.1 then .inr (cond i.2.2 (.inr i.1) (.inl i.1)) else .inl ()).comp (.pair 0 (.pair .snd (.pull (.inl ·.1) - .snd)))

def rest (A : Matrix α β (J ⊕ C)) (g : C → Ω.Sub (Unit ⊕ Unit)) : Ω.Sub (α ⊕ α × β) := solutions fun p q => (A p q).elim (fun _ => ⊤) g

variable [Tensor Ω] [Tensor Ω'] (A : Matrix α β (J ⊕ C)) (l : J → Site) (X : J × Bool → Ω.Sub Unit) (g : C → Ω.Sub (Unit ⊕ Unit))

theorem map_idem (x : Spec Ω Ω') (X Y : Ω.Sub Unit) : x (idem X Y) = idem (x X) (x Y) :=
  ((x.inf_le ..).trans (inf_le_inf (x.comap_le ..) (x.comap_le ..))).antisymm (by change idem _ _ ≤ _; rw [idem_eq, ← x.map_prod]; exact (x.map_le ..).trans_eq (by rw [← idem_eq]; rfl))

def formRank : ℝ := Fintype.card α - rk (rest A g ⊓ ker (reader A)) - meet (l ·.2.1) (X ·.2) ((rest A g).map (reader A))

theorem relRank_eq (S : Site → Set Site) {T : Set Site} (d : Pairwise fun i j => Disjoint (S i) (S j)) (x : ∀ j, On (S (l j.1)) (X j)) (off : ∀ j, On Tᶜ (X j))
    (on : ∀ p q c, A p q = .inr c → On T (g c)) : (relRank fun p q => (A p q).elim (fun j => idem (X (j, false)) (X (j, true))) g) = formRank A l X g := by
  rw [formRank, meet_eq (l := (l ·.2.1)) (A := (X ·.2)) (K := (rest A g).map (reader A)) (·.elim T (S · ∩ Tᶜ)) ?_ (fun _ => On.inter (x _) (off _))
    (Class.map _ (solutions_mem fun p q => by cases e : A p q; exacts [Class.top _, on _ _ _ e]))]
  · have : (solutions fun p q => (A p q).elim (fun j => idem (X (j, false)) (X (j, true))) g) = rest A g ⊓ (box (X ·.2)).comap (reader A) := by
      ext x; simp only [mem_inf, rest, mem_solutions, Lin.Sub.mem_comap, Sheaf.mem_box, Prod.forall]
      rw [and_right_comm]; simp only [← forall_and]
      refine and_congr_left' (forall₂_congr fun p q => ?_)
      have z j : (fun _ => 0) ∈ X j := zero_mem _
      rcases e : A p q with j | c <;> simp [reader, e, z, Lin.Sub.Rel.eq_1 ⊤]
      exact ⟨fun h k => by by_cases j = k <;> simp_all [Pi.sub_def], fun h => by simpa [e, Pi.sub_def] using h j⟩
    rw [relRank, ← solutions.eq_1 fun p q => (A p q).elim (fun j => idem (X (j, false)) (X (j, true))) g, this]
    generalize rest A g = K, (box (X ·.2) : Ω.Sub ((α × β) × _)) = Y, reader A = f
    rw [← rk_exact f (K ⊓ _), map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le), inf_comm Y, sub_sub]
  rintro (_ | i) (_ | j) n
  exacts [(n rfl).elim, disjoint_compl_right.inf_right' _, disjoint_compl_left.inf_left' _, ((d (by simpa using n)).inf_left _).inf_right _]

theorem formRank_map {N : SubField Ω} (σ : PartialFieldEmb N Ω') (mem : ∀ c, N (g c)) {Y : J × Bool → _}
    (h : ∀ K : Ω.Sub ((α × β) × _), N K → meet (l ·.2.1) (Y ·.2) (σ K) = meet (l ·.2.1) (X ·.2) K) : formRank A l Y (σ <| g ·) = formRank A l X g := by
  have m p q : N ((A p q).elim (fun _ => ⊤) g) := by cases A p q <;> simp [mem]
  have k : N (rest A g) := solutions_mem m
  have e p q : σ ((A p q).elim (fun _ => ⊤) g) = (A p q).elim (fun _ => ⊤) (σ <| g ·) := by cases A p q <;> simp
  have : rest A (σ <| g ·) = σ (rest A g) := by simp (disch := (intros; in_class)) only [rest, solutions, σ.map_inf, σ.map_inter, σ.map_comap, σ.map_bot, e]
  rw [formRank, formRank, this, ← h _ (N.map k), ← σ.rk_eq (N.inf k (N.comap N.bot))]; simp (disch := in_class) only [σ.map_inf, σ.map_comap, σ.map_bot, σ.map_map]

theorem formRank_along (e) : formRank A l X (along e <| g ·) = formRank A l X g := by
  obtain ⟨π, h⟩ := (eventually_all.2 fun p : α × β => eventually_along e ((A p.1 p.2).elim (fun _ => ⊤) g)).exists
  have k p q : along e ((A p q).elim (fun _ => ⊤) g) = (A p q).elim (fun _ => ⊤) (along e <| g ·) := by cases A p q <;> simp
  rw [formRank, formRank, show rest A (along e <| g ·) = perm π (rest A g) by simp [rest, solutions, ← h, k], ← Hom.map_map, meet_perm, ← (perm π).rk_eq (rest A g ⊓ _)]; simp

theorem formRank_alike {Λ : Type} (e : Λ ↪ Site) (k : J → Λ) (m : J × Bool → Mark) {P Q : Λ → Mark → Ω.Sub Unit} (h : ∀ l, Alike 0 (P l) (Q l)) :
    formRank A (e <| k ·) (fun j => P (k j.1) (m j)) g = formRank A (e <| k ·) (fun j => Q (k j.1) (m j)) g := by
  refine congrArg (_ - ·) (dist_le_zero.1 ((Alike.legs (ε := 0) (fun s => ?_) _).trans_eq (mul_zero _)))
  obtain ⟨l, rfl⟩ | no := em (∃ l, e l = s)
  · convert (h l).comp fun a : {a : (α × β) × J × Bool // e (k a.2.1) = e l} => m a.1.2 using 2 with a a <;> simp only [e.injective a.2]
  exact .of_dist fun a => (no ⟨_, a.2⟩).elim

section
variable {I : Type} (𝒰 : Ultrafilter I) {E : I → Lin} [∀ i, Tensor (E i)]

theorem tendsto_relRank (A : ∀ i, α → β → (E i).Sub (Unit ⊕ Unit)) [∀ p q, HasLim (A · p q)] :
    Tendsto (fun i => relRank (A i)) 𝒰 (𝓝 (relRank fun p q => ulim 𝒰 (A · p q))) := by
  have : HasLim fun i => solutions (A i) := by unfold solutions; infer_instance
  simpa [relRank, solutions] using (Maass.tendsto_rk_ultralimit 𝒰 fun i => solutions (A i)).const_sub (Fintype.card α : ℝ)

theorem tendsto_formRank (X : ∀ i, J × Bool → (E i).Sub Unit) (g : ∀ i, C → (E i).Sub (Unit ⊕ Unit)) [∀ j, HasLim (X · j)] [∀ c, HasLim (g · c)] :
    Tendsto (fun i => formRank A l (X i) (g i)) 𝒰 (𝓝 (formRank A l (fun j => ulim 𝒰 (X · j)) fun c => ulim 𝒰 (g · c))) := by
  have (p : α) (q : β) : HasLim fun i => (A p q).elim (fun _ => ⊤) (g i) := by cases A p q <;> dsimp <;> infer_instance
  have e p q : (ulim 𝒰 fun i => (A p q).elim (fun _ => ⊤) (g i)) = (A p q).elim (fun _ => ⊤) fun c => ulim 𝒰 (g · c) := by cases A p q <;> simp
  have : HasLim fun i => rest A (g i) := by unfold rest solutions; infer_instance
  have : (rest A fun c => ulim 𝒰 (g · c)) = ulim 𝒰 fun i => rest A (g i) := by simp [rest, solutions, e]
  simpa [formRank, this] using ((Maass.tendsto_rk_ultralimit 𝒰 fun i => rest A (g i) ⊓ ker (reader A)).const_sub (Fintype.card α : ℝ)).sub
    (tendsto_meet_ultralimit 𝒰 (l ·.2.1) (fun i a => X i a.2) fun i => (rest A (g i)).map (reader A))

end

theorem relRank_conj {A B : α → β → Ω.Sub (Unit ⊕ Unit)} (u : Ω.Map Unit Unit) (inj : Function.Injective u) (h : ∀ p q x y, (A p q).Rel x y → (B p q).Rel (u x) (u y)) :
    relRank B ≤ relRank A := by
  refine sub_le_sub_left (((diag fun _ => u).rk_image_eq (solutions A) fun x y e => funext fun i => congrFun (inj (funext fun _ => congrFun e i)) ()).ge.trans
    (rk_mono (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_solutions.2 ?_)))) _
  refine (mem_solutions.1 m).imp (fun k p q => h _ _ _ _ (k p q)) fun k q => ?_
  simpa using! congr(u $(show ∑ p, (fun _ : Unit => x (.inr (p, q))) = 0 by ext; simp [k]) ())

def matrixMap [Ground] (A : Matrix α β Ops) : Setting.L.Map α β :=
  (Lin.Map.comp (.ofMat (.pull (·, ()))) ((Lin.Map.matrix fun q p => toMap (A p q)).comp (.ofMat (.pull Prod.fst)))).copy
    (fun x q => ∑ p, toMap (A p q) (fun _ => x p) ()) (by simp [finsum_eq_sum_of_fintype])

theorem matrixMap_apply [Ground] (A : Matrix α β Ops) (x q) : matrixMap A x q = ∑ p, toMap (A p q) (fun _ => x p) () := rfl

theorem mrank_eq_ker [Ground] (A : Matrix α β Ops) : mrank A = Fintype.card α - rk (matrixMap A).ker := by
  have size {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β Ops) : rk (matrixMap A).range = Fintype.card α - rk (matrixMap A).ker := by
    simpa using eq_sub_of_add_eq' (matrixMap A).rk_ker_add_range
  have : IsMatrixRank (A := Ops) fun _ _ _ _ A => rk (matrixMap A).range := by
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · have mul {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (a : Matrix α β Ops) (b : Matrix β γ Ops) : matrixMap (a * b) = (matrixMap b).comp (matrixMap a) := by
        ext x q; simp only [Lin.Map.comp_apply, matrixMap_apply, Matrix.mul_apply, Ground.toMap_sum, Lin.Map.sum_apply, Finset.sum_apply]
        exact Finset.sum_comm.trans (Fintype.sum_congr _ _ fun r => (map_sum (Mirror.of.symm (b r q)) _ _).symm)
      simp only [mul, Lin.Map.range, Lin.Map.image_comp]; grw [(matrixMap c).rk_image_le, le_top (a := (matrixMap a).image ⊤)]
    rw [size, size, size, show (matrixMap (.fromBlocks a 0 0 b)).ker = (matrixMap a).ker.prod (matrixMap b).ker by ext; simp [matrixMap_apply, funext_iff], rk_prod,
      Fintype.card_sum]; push_cast; ring
  simpa [size, show (matrixMap (1 : Matrix Unit Unit Ops)).ker = ⊥ by ext; simp [matrixMap_apply, funext_iff, Unique.forall_iff]] using (this.eq A).symm

theorem relRank_graph (A : α → β → Ω.Map Unit Unit) {K : Ω.Sub α} (h : ∀ x, x ∈ K ↔ ∀ q, ∑ p, A p q (fun _ => x p) () = 0) :
    (relRank fun p q => (A p q).graph) = Fintype.card α - rk K := by
  have mem x := mem_solutions (A := fun p q => (A p q).graph) (x := x)
  simp only [Lin.Map.rel_graph, funext_iff, Unique.forall_iff] at mem
  refine congrArg (_ - ·) ((rk_map_eq (f := .fst) fun x m z => ?_).symm.trans (congrArg rk ?_))
  · replace z p : x (.inl p) = 0 := by simpa using congrFun z p
    ext (p | ⟨p, q⟩); exacts [z p, by simp [← ((mem x).1 m).1, z, ← Pi.zero_def]]
  ext x; rw [mem_map_fst, h]
  exact ⟨fun ⟨y, m⟩ q => (Fintype.sum_congr _ _ (((mem _).1 m).1 · q)).trans (((mem _).1 m).2 q),
    fun h => ⟨fun p => A p.1 p.2 (fun _ => x p.1) (), (mem _).2 ⟨fun _ _ => rfl, h⟩⟩⟩

theorem mrank_eq_relRank [Ground] (A : Matrix α β Ops) : mrank A = relRank fun p q => (toMap (A p q)).graph :=
  (mrank_eq_ker A).trans (relRank_graph _ (by simp [funext_iff, matrixMap_apply])).symm

theorem dist_relRank {A B : α → β → Ω.Sub (Unit ⊕ Unit)} (h : ∀ p q, dist (A p q) (B p q) ≤ ε) : dist (relRank A) (relRank B) ≤ Nat.card (α × β) * ε := by
  have e (X Y : α × β → Ω.Sub (α ⊕ α × β)) (K) (h : ∀ p, dist (X p) (Y p) ≤ ε) : dist (rk (inter X ⊓ K)) (rk (inter Y ⊓ K)) ≤ Nat.card (α × β) * ε := by
    have e (X : α × β → Ω.Sub (α ⊕ α × β)) : inter X = (pi X).comap (.pull Prod.snd) := by ext; simp
    grw [Real.dist_eq, abs_rk_sub_le, dist_inf_inf, dist_self, add_zero, e, e, dist_comap_le, dist_pi, Finset.sum_le_sum fun p _ => h p]; simp
  rw [relRank, relRank, dist_sub_left]; exact e _ _ _ fun p => (dist_comap_le _ _ _).trans (h p.1 p.2)

theorem dist_formRank {Γ : J → Ω.Sub (Unit ⊕ Unit)} {M} (z : 0 ≤ ε) (like : Alike ε M X) (lies : ∀ j, On (.range (part (l j))) (Γ j))
    (near : ∀ j, dist (Γ j) (idem (leg (l j) (M (j, false))) (leg (l j) (M (j, true)))) ≤ ε) (apart : ∀ p q c j, A p q = .inr c → Indep (Γ j) (g c)) :
    |formRank A l X g - relRank fun p q => (A p q).elim Γ g| ≤ (2 * Nat.card ((α × β) × J × Bool) + 3 * Nat.card (α × β)) * ε := by
  obtain ⟨S, left, right⟩ := Indep.exists_common (X := Γ) (Y := fun p : α × β => (A p.1 p.2).elim (fun _ => ⊤) g) fun j p => by
    cases e : A p.1 p.2; exacts [.top_right, apart _ _ _ j e]
  let Y (j : J × Bool) := (Γ j.1).map (cond j.2 (.fst - .snd) .snd)
  have close j : dist (Y j) (leg (l j.1) (M j)) ≤ ε := by
    have := (dist_map_le (cond j.2 (.fst - .snd) .snd) _ _).trans (near j.1)
    obtain ⟨j, _ | _⟩ := j <;> simpa only [Y, cond, map_of_idem] using this
  have a := relRank_eq A l Y g (.range <| part ·) (T := Sᶜ) disjoint_legs (fun _ => Class.map _ (lies _))
    (fun j => by rw [compl_compl]; exact Class.map _ (left j.1)) fun p q c e => by simpa [e] using right (p, q)
  clear_value Y
  have u := dist_relRank (ε := 3 * ε) (A := fun p q => (A p q).elim (fun j => idem (Y (j, false)) (Y (j, true))) g) (B := fun p q => (A p q).elim Γ g) fun p q => by
    obtain j | _ := A p q; swap; simpa
    grw [Sum.elim_inl, Sum.elim_inl, dist_triangle_right, near j, idem, idem, dist_inf_inf, dist_comap_le, dist_comap_le, close (j, false), close (j, true)]; linarith
  have v := ((Alike.of_dist close).comp Prod.snd).dist_meet (l ·.2.1) ((rest A g).map (reader A))
  have w := (like.comp Prod.snd).dist_meet (l ·.2.1) ((rest A g).map (reader A))
  rw [meet_along (part ·)] at v; rw [a] at u
  simp only [formRank, Real.dist_eq, abs_le] at u v w ⊢; constructor <;> linarith [u.1, u.2, v.1, v.2, w.1, w.2]

def markOf {Λ : Type} (s : J → Λ × Qbar × ℝ) (j : J × Bool) : Mark := (cond j.2 (some (s j.1).2.1) none, (s j.1).2.2)

theorem transpose_rem (n) (b : Qbar) (t) : (Line.rem n b t).transpose = matrixOf n (remainder b ⌈clamp t * n⌉₊) := by
  rw [clamp, max_mul_of_nonneg _ _ n.cast_nonneg, min_mul_of_nonneg _ _ n.cast_nonneg]
  simp only [Nat.ceil_mono.map_max, Nat.ceil_mono.map_min, zero_mul, one_mul, Nat.ceil_zero, Nat.ceil_natCast, Nat.zero_max, remainder_min]; rfl

theorem exists_finite {S : Type} (A : Matrix α β (S ⊕ C)) : ∃ (J : Type) (_ : Finite J) (s : J → S) (B : Matrix α β (J ⊕ C)), B.map (Sum.map s id) = A := by
  have (p : α) (q : β) : ∃ b : (Sum.inl ⁻¹' Set.range fun p : α × β => A p.1 p.2) ⊕ C, b.map Subtype.val id = A p q := by
    rcases e : A p q with s | c; exacts [⟨.inl ⟨s, (p, q), e⟩, rfl⟩, ⟨.inr c, rfl⟩]
  choose B e using this
  exact ⟨_, ((Set.finite_range _).preimage Sum.inl_injective.injOn).to_subtype, _, B, Matrix.ext e⟩

def name {Λ : Type} [Fintype Λ] : Λ ↪ Site := (((Fintype.equivFin Λ).toEmbedding.trans Fin.valEmbedding).trans Nat.castEmbedding).trans site.toEmbedding

end GaussianVarieties.Pascal
