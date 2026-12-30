import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Defs

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

section
variable {L L' : Lin} {a b p : Op L} {X Y : L.Sub Unit} {v : Unit → L.M}

theorem mem_graph {a : Op L} {x} : x ∈ a.graph ↔ a (x (.inl ())) = x (.inr ()) := by
  simpa [Lin.Sub.Rel] using (Op.rel_graph (x := a) (v := x ∘ .inl) (w := x ∘ .inr))

@[simp] theorem mem_img : v ∈ img a X ↔ ∃ x, (fun _ => x) ∈ X ∧ a x = v () := by
  simp only [img, Lin.Sub.mem_map, mem_inf, mem_graph, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨fun ⟨x, ⟨h, m⟩, e⟩ => ⟨x (.inl ()), m, h.trans (congrFun e ())⟩, fun ⟨x, m, h⟩ => ⟨Sum.elim (fun _ => x) v, ⟨h, m⟩, rfl⟩⟩

@[simp] theorem mem_pre : v ∈ pre a X ↔ (fun _ => a (v ())) ∈ X := by
  simp only [pre, Lin.Sub.mem_map, mem_inf, mem_graph, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨fun ⟨x, ⟨h, m⟩, e⟩ => by subst e; simp only [h]; exact m, fun m => ⟨Sum.elim v fun _ => a (v ()), ⟨rfl, m⟩, rfl⟩⟩

theorem img_le_iff : img a X ≤ Y ↔ X ≤ pre a Y :=
  ⟨fun h v m => mem_pre.2 (h (mem_img.2 ⟨v (), m, rfl⟩)), fun h v m => by
    obtain ⟨x, m, e⟩ := mem_img.1 m
    have := mem_pre.1 (h m); simp only [e] at this; exact this⟩

theorem gc_img (a : Op L) : GaloisConnection (img a) (pre a) := fun _ _ => img_le_iff

@[gcongr] theorem img_mono (h : X ≤ Y) : img a X ≤ img a Y := (gc_img a).monotone_l h
@[gcongr] theorem pre_mono (h : X ≤ Y) : pre a X ≤ pre a Y := (gc_img a).monotone_u h
theorem img_sup : img a (X ⊔ Y) = img a X ⊔ img a Y := (gc_img a).l_sup
theorem pre_inf : pre a (X ⊓ Y) = pre a X ⊓ pre a Y := (gc_img a).u_inf
@[simp] theorem img_bot : img a ⊥ = ⊥ := (gc_img a).l_bot
@[simp] theorem pre_top : pre a ⊤ = ⊤ := (gc_img a).u_top
@[simp] theorem img_top : img a ⊤ = a.range := by ext; simp
@[simp] theorem pre_bot : pre a ⊥ = a.ker := by ext; simp [funext_iff]
@[simp] theorem img_one : img 1 X = X := by ext; simp
@[simp] theorem img_zero : img 0 X = ⊥ := bot_unique <| (img_mono le_top).trans (by simp)
theorem img_mul : img (a * b) X = img a (img b X) := by ext; simp
theorem img_range : img a b.range = (a * b).range := by rw [← img_top, ← img_mul, img_top]
theorem img_le_range : img a X ≤ a.range := (img_mono le_top).trans img_top.le

theorem img_add_le : img (a + b) X ≤ img a X ⊔ img b X := img_le_iff.2 fun v m =>
  mem_pre.2 <| Lin.Sub.mem_sup.2 ⟨fun _ => a (v ()), mem_img.2 ⟨_, m, rfl⟩, fun _ => b (v ()), mem_img.2 ⟨_, m, rfl⟩, rfl⟩

theorem img_map (φ : Hom L L') : img (a.map φ) (φ X) = φ (img a X) := by simp [img]
theorem pre_map (φ : Hom L L') : pre (a.map φ) (φ X) = φ (pre a X) := by simp [pre]

theorem keeps_iff : Keeps a X ↔ ∀ x, (fun _ => x) ∈ X → (fun _ => a x) ∈ X :=
  img_le_iff.trans ⟨fun h _ m => mem_pre.1 (h m), fun h v m => mem_pre.2 (h (v ()) m)⟩

theorem range_le_idem (i : p * p = p) : a.range ≤ p.range ↔ p * a = a :=
  ⟨fun h => Op.ext fun x => (Op.mem_range_idem i).1 (h (x := fun _ => a x) (by simp)), fun h => h ▸ Op.range_mul_le⟩

theorem keeps_range (i : p * p = p) : Keeps a p.range ↔ p * (a * p) = a * p := by rw [Keeps, img_range, range_le_idem i]

namespace Keeps

@[simp] theorem top : Keeps a ⊤ := le_top
@[simp] theorem bot : Keeps a ⊥ := img_bot.le
@[simp] theorem one : Keeps 1 X := img_one.le
@[simp] theorem zero : Keeps 0 X := img_zero.trans_le bot_le
theorem inf (h : Keeps a X) (k : Keeps a Y) : Keeps a (X ⊓ Y) := le_inf ((img_mono inf_le_left).trans h) ((img_mono inf_le_right).trans k)
theorem sup (h : Keeps a X) (k : Keeps a Y) : Keeps a (X ⊔ Y) := img_sup.trans_le (sup_le_sup h k)
theorem mul (h : Keeps a X) (k : Keeps b X) : Keeps (a * b) X := img_mul.trans_le ((img_mono k).trans h)
theorem add (h : Keeps a X) (k : Keeps b X) : Keeps (a + b) X := img_add_le.trans (sup_le h k)
theorem neg (h : Keeps a X) : Keeps (-a) X := keeps_iff.2 fun x m => neg_mem (s := X) (keeps_iff.1 h x m)
theorem map (h : Keeps a X) (φ : Hom L L') : Keeps (a.map φ) (φ X) := (img_map φ).trans_le (φ.mono h)

theorem finsetInf {α : Type*} {s : Finset α} {X : α → L.Sub Unit} (h : ∀ i ∈ s, Keeps a (X i)) : Keeps a (s.inf X) :=
  Finset.inf_induction top (fun _ h _ k => h.inf k) h

end Keeps

def stabiliser (X : L.Sub Unit) : Subring (Op L) where
  carrier := {a | Keeps a X}
  mul_mem' := Keeps.mul
  one_mem' := Keeps.one
  add_mem' := Keeps.add
  zero_mem' := Keeps.zero
  neg_mem' := Keeps.neg

@[simp] theorem mem_stabiliser : a ∈ stabiliser X ↔ Keeps a X := .rfl

theorem rk_img [Ranked L] : rk (img a X) = exc X a.ker := by
  have i (Y : L.Sub (Unit ⊕ Unit)) (l : Y ≤ a.graph) : rk (Y.map .fst) = rk Y := rk_map_eq fun x m z => by
    have z : x (.inl ()) = 0 := by simpa using congrFun z ()
    ext (_ | _); exacts [z, by simpa [z] using (mem_graph.1 (l m)).symm]
  have := rk_exact .snd (a.graph ⊓ X.comap .fst)
  rw [← i _ (inf_le_left.trans inf_le_left), ← i _ inf_le_left, inf_right_comm, map_inf_comap, map_inf_comap, ← pre] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, img]; simp only [pre_bot, Op.graph_fst, top_inf_eq] at this; linarith

theorem Definable.mono [Ranked L] {A B : Set (Op L)} (h : Definable A X) (l : A ⊆ B) : Definable B X := by
  induction h with
  | bot => exact .bot
  | top => exact .top
  | img m _ h => exact .img (l m) h
  | pre m _ h => exact .pre (l m) h
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k
  | lim _ t h => exact .lim h t

theorem Definable.map [Ranked L] [Ranked L'] {A : Set (Op L)} {B : Set (Op L')} (h : Definable A X) (φ : Emb L L')
    (l : ∀ a ∈ A, a.map φ.toHom ∈ B) : Definable B (φ X) := by
  induction h with
  | bot => simpa using Definable.bot
  | top => simpa using Definable.top
  | img m _ h => rw [← img_map]; exact .img (l _ m) h
  | pre m _ h => rw [← pre_map]; exact .pre (l _ m) h
  | sup _ _ h k => simpa using h.sup k
  | inf _ _ h k => simpa using h.inf k
  | lim _ t h => exact .lim h ((φ.continuous.tendsto _).comp t)

theorem img_smul [Sited L] (g : Laurent.Sym) : img (g • a) (perm g X) = perm g (img a X) := img_map _
theorem Keeps.smul [Sited L] (h : Keeps a X) (g : Laurent.Sym) : Keeps (g • a) (perm g X) := h.map _

theorem keeps_of_lies [Tensor L] {S : Set Site} (o : On S X) (l : Lies Sᶜ a) : Keeps a X :=
  keeps_iff.2 fun _ m => Op.apply_mem ⟨S, o, Op.lies_iff.1 l⟩ m

end

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {j : SitedFieldEmbedding k L} {a : Op k} {X : k.Sub Unit}

theorem img_up : img (up j a) (j X) = j (img a X) := img_map _
theorem Keeps.up (h : Keeps a X) (j : SitedFieldEmbedding k L) : Keeps (up j a) (j X) := h.map _

omit [Complete k] [Products k] in
@[simp] theorem Mod.mem_copy {M : Mod k} {g : Laurent.Sym} : a ∈ (M.copy g).ring ↔ g⁻¹ • a ∈ M.ring := .rfl

theorem Mod.IsSub.copy {M : Mod k} {P} (h : M.IsSub j P) (g : Laurent.Sym) : (M.copy g).IsSub j (perm g P) :=
  ⟨On.image h.lies g, fun m => by simpa [map_smul] using (h.keeps (Mod.mem_copy.1 m)).smul g⟩

theorem Mod.isSub_product {M : Mod k} {P : ℕ → L.Sub Unit} (h : ∀ i, M.IsSub j (P i)) (g n) : (M.pow g n).IsSub j (product g P n) :=
  ⟨Class.finsetInf _ fun i m => On.mono ((h i).copy (g i)).lies (Set.subset_iUnion_of_subset ⟨i, Finset.mem_range.1 m⟩ le_rfl),
    fun a => .finsetInf fun i m => ((h i).copy (g i)).keeps (Subring.mem_iInf.1 a ⟨i, Finset.mem_range.1 m⟩)⟩

end FormsAsCovers.Tuples
