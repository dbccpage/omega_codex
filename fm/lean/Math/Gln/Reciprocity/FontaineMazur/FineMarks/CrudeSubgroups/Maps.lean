import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Defs

noncomputable section

open FontaineMazurTheory.Traces Function

namespace FontaineMazurTheory.Fine.Elements

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β)
  {A B C D : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, AddCommGroup (D i)] (f f' : ∀ i, A i →+ B i) (x x' : E.El A) (y y' : E.El B)
  (z : E.El fun i => A i × B i)

theorem map_congr {f g : ∀ i, A i →+ B i} (h : ∀ i a, f i a = g i a) : E.map f = E.map g :=
  congrArg _ (funext fun i => AddMonoidHom.ext (h i))

def eval : (∀ i, A i →+ B i) →+ E.El B := .mk' (E.map · x) (E.add_map · · x)

@[simp] theorem zero_map : E.map (fun i => (0 : A i →+ B i)) x = 0 := (E.eval x).map_zero

@[simp] theorem neg_map : E.map (fun i => -f i) x = -E.map f x := (E.eval x).map_neg f

@[simp] theorem sub_map : E.map (fun i => f i - f' i) x = E.map f x - E.map f' x := (E.eval x).map_sub f f'

@[simp] theorem nsmul_map (n : ℕ) : E.map (fun i => n • f i) x = n • E.map f x := map_nsmul (E.eval x) n f

@[simp] theorem sum_map {J : Type*} (s : Finset J) (f : J → ∀ i, A i →+ B i) :
    E.map (fun i => ∑ j ∈ s, f j i) x = ∑ j ∈ s, E.map (f j) x := by
  rw [← Finset.sum_fn]
  exact map_sum (E.eval x) f s

theorem map_map {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i} (k : ∀ i, A i →+ C i)
    (h : ∀ i a, g i (f i a) = k i a) (x) : E.map g (E.map f x) = E.map k x := by
  rw [← comp_map, E.map_congr (g := k) h]

theorem map_comm {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ D i} {f' : ∀ i, A i →+ C i} {g' : ∀ i, C i →+ D i}
    (h : ∀ i a, g i (f i a) = g' i (f' i a)) (x) : E.map g (E.map f x) = E.map g' (E.map f' x) :=
  (E.map_map _ h x).trans (E.comp_map g' f' x)

theorem map_map_eq_zero {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i} (h : ∀ i a, g i (f i a) = 0) (x) :
    E.map g (E.map f x) = 0 := (E.map_map _ h x).trans (E.zero_map x)

theorem map_map_eq_self {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ A i} (h : ∀ i a, g i (f i a) = a) (x) :
    E.map g (E.map f x) = x := (E.map_map _ h x).trans (E.id_map x)

theorem map_injective [S.Moderate A] {f : ∀ i, A i →+ B i} (h : ∀ i, Injective (f i)) : Injective (E.map f) :=
  (injective_iff_map_eq_zero _).2 fun x e => by
    obtain ⟨y, rfl⟩ := E.exists_map (f := fun i => (0 : A i →+ A i)) (fun i a k => ⟨0, h i (by simp [k])⟩) e
    exact E.zero_map y

theorem map_surjective [S.Moderate A] [S.Moderate B] {f : ∀ i, A i →+ B i} (h : ∀ i, Surjective (f i)) :
    Surjective (E.map f) := fun y => E.exists_map (fun i b _ => h i b) (E.zero_map (B := B) y)

theorem range_map_eq_ker [S.Moderate A] [S.Moderate B] {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
    (h : ∀ i b, g i b = 0 ↔ ∃ a, f i a = b) : (E.map f).range = (E.map g).ker :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact E.map_map_eq_zero (fun i a => (h ..).2 ⟨a, rfl⟩) x)
    fun _ => E.exists_map fun i b => (h i b).1

theorem map_eq_zero_of_ker_le [S.Moderate A] {f : ∀ i, A i →+ B i} {g : ∀ i, A i →+ C i}
    (h : ∀ i a, f i a = 0 → g i a = 0) {x} (e : E.map f x = 0) : E.map g x = 0 := by
  obtain ⟨y, rfl⟩ := E.exists_map (f := fun i => (f i).ker.subtype) (fun i a k => ⟨⟨a, k⟩, rfl⟩) e
  exact E.map_map_eq_zero (fun i (a : (f i).ker) => h i a a.2) y

def fst : (E.El fun i => A i × B i) →+ E.El A := E.map fun _ => .fst _ _

def snd : (E.El fun i => A i × B i) →+ E.El B := E.map fun _ => .snd _ _

def pair : E.El fun i => A i × B i := E.map (fun _ => .inl _ _) x + E.map (fun _ => .inr _ _) y

@[simp] theorem fst_map : (E.map fun i => .fst (A i) (B i)) = E.fst := rfl

@[simp] theorem snd_map : (E.map fun i => .snd (A i) (B i)) = E.snd := rfl

theorem map_pair {k : ∀ i, A i × B i →+ C i} (f : ∀ i, A i →+ C i) (g : ∀ i, B i →+ C i)
    (h : ∀ i a b, k i (a, b) = f i a + g i b) (x y) : E.map k (E.pair x y) = E.map f x + E.map g y := by
  rw [pair, map_add, E.map_map f (by simp [h]), E.map_map g (by simp [h])]

@[simp] theorem fst_pair : E.fst (E.pair x y) = x := by
  rw [fst, E.map_pair (fun _ => .id _) (fun _ => 0) (by simp)]; simp

@[simp] theorem snd_pair : E.snd (E.pair x y) = y := by
  rw [snd, E.map_pair (fun _ => 0) (fun _ => .id _) (by simp)]; simp

@[simp] theorem pair_fst_snd : E.pair (E.fst z) (E.snd z) = z := by
  rw [pair, fst, snd, ← comp_map, ← comp_map, ← add_map, E.map_congr (g := fun _ => .id _) (by simp), id_map]

theorem prod_ext {z z' : E.El fun i => A i × B i} (h : E.fst z = E.fst z') (k : E.snd z = E.snd z') : z = z' := by
  rw [← E.pair_fst_snd z, h, k, pair_fst_snd]

theorem exists_eq_pair : ∃ x y, z = E.pair x y := ⟨_, _, (E.pair_fst_snd z).symm⟩

theorem forall_pair {p : (E.El fun i => A i × B i) → Prop} : (∀ z, p z) ↔ ∀ x y, p (E.pair x y) :=
  ⟨fun h _ _ => h _, fun h z => E.pair_fst_snd z ▸ h ..⟩

theorem exists_pair {p : (E.El fun i => A i × B i) → Prop} : (∃ z, p z) ↔ ∃ x y, p (E.pair x y) :=
  ⟨fun ⟨z, h⟩ => ⟨_, _, (E.pair_fst_snd z).symm ▸ h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

@[simp] theorem pair_inj {x x' : E.El A} {y y' : E.El B} : E.pair x y = E.pair x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨by simpa using congrArg E.fst h, by simpa using congrArg E.snd h⟩, fun h => by rw [h.1, h.2]⟩

@[simp] theorem pair_zero : E.pair (0 : E.El A) (0 : E.El B) = 0 := E.prod_ext (by simp) (by simp)

@[simp] theorem pair_eq_zero {x : E.El A} {y : E.El B} : E.pair x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← pair_zero, pair_inj]

@[simp] theorem pair_add_pair : E.pair x y + E.pair x' y' = E.pair (x + x') (y + y') := E.prod_ext (by simp) (by simp)

@[simp] theorem pair_sub_pair : E.pair x y - E.pair x' y' = E.pair (x - x') (y - y') := E.prod_ext (by simp) (by simp)

@[simp] theorem neg_pair : -E.pair x y = E.pair (-x) (-y) := E.prod_ext (by simp) (by simp)

theorem map_eq_pair {k : ∀ i, A i →+ B i × C i} (f : ∀ i, A i →+ B i) (g : ∀ i, A i →+ C i)
    (h : ∀ i a, k i a = (f i a, g i a)) (x) : E.map k x = E.pair (E.map f x) (E.map g x) :=
  E.prod_ext (by rw [fst_pair]; exact E.map_map _ (by simp [h]) x)
    (by rw [snd_pair]; exact E.map_map _ (by simp [h]) x)

@[simp] theorem prod_map (g : ∀ i, A i →+ C i) :
    E.map (fun i => (f i).prod (g i)) x = E.pair (E.map f x) (E.map g x) := E.map_eq_pair f g (by simp) x

@[simp] theorem inl_map : E.map (fun i => .inl (A i) (B i)) x = E.pair x 0 := by rw [pair, map_zero, add_zero]

@[simp] theorem inr_map : E.map (fun i => .inr (A i) (B i)) y = E.pair 0 y := by rw [pair, map_zero, zero_add]

@[simp] theorem coprod_map (f : ∀ i, A i →+ C i) (g : ∀ i, B i →+ C i) :
    E.map (fun i => (f i).coprod (g i)) z = E.map f (E.fst z) + E.map g (E.snd z) := by
  simp only [AddMonoidHom.coprod, add_map, comp_map, fst_map, snd_map]

@[simp] theorem prodMap_map (f : ∀ i, A i →+ C i) (g : ∀ i, B i →+ D i) :
    E.map (fun i => (f i).prodMap (g i)) z = E.pair (E.map f (E.fst z)) (E.map g (E.snd z)) := by
  simp only [AddMonoidHom.prodMap, prod_map, comp_map, fst_map, snd_map]

@[simps!] def both (u : E.El A →+ E.El B) (v : E.El A →+ E.El C) : E.El A →+ E.El fun i => B i × C i :=
  .mk' (fun x => E.pair (u x) (v x)) (by simp)

def prod (X : AddSubgroup (E.El A)) (Y : AddSubgroup (E.El B)) : AddSubgroup (E.El fun i => A i × B i) :=
  X.comap E.fst ⊓ Y.comap E.snd

@[simp] theorem mem_prod {X : AddSubgroup (E.El A)} {Y : AddSubgroup (E.El B)} {z} :
    z ∈ E.prod X Y ↔ E.fst z ∈ X ∧ E.snd z ∈ Y := .rfl

def graph (u : E.El A →+ E.El B) : AddSubgroup (E.El fun i => A i × B i) := (u.comp E.fst).eqLocus E.snd

@[simp] theorem mem_graph {u : E.El A →+ E.El B} {z} : z ∈ E.graph u ↔ u (E.fst z) = E.snd z := .rfl

variable {J : Type}

def proj (j : J) : (E.El fun i => J → A i) →+ E.El A := E.map fun i => Pi.evalAddMonoidHom (fun _ => A i) j

@[simp] theorem eval_map (j : J) : (E.map fun i => Pi.evalAddMonoidHom (fun _ => A i) j) = E.proj j := rfl

theorem proj_map {k : ∀ i, A i →+ J → B i} {j : J} (h : ∀ i a, k i a j = f i a) (x) :
    E.proj j (E.map k x) = E.map f x := E.map_map f h x

variable [Fintype J]

open Classical in
def tuple (x : J → E.El A) : E.El fun i => J → A i := ∑ j, E.map (fun i => .single (fun _ => A i) j) (x j)

@[simp] theorem proj_tuple (x : J → E.El A) (j : J) : E.proj j (E.tuple x) = x j := by
  rw [tuple, map_sum, proj, Fintype.sum_eq_single j fun k ne => E.map_map_eq_zero (by simp [ne]) _]
  exact E.map_map_eq_self (by simp) _

@[simp] theorem tuple_proj (x : E.El fun i => J → A i) : (E.tuple fun j => E.proj j x) = x := by
  simp only [tuple, proj, ← comp_map, ← sum_map]
  rw [E.map_congr (g := fun _ => .id _) (by simp [Finset.univ_sum_single]), id_map]

theorem tuple_ext {x y : E.El fun i => J → A i} (h : ∀ j, E.proj j x = E.proj j y) : x = y := by
  rw [← E.tuple_proj x, funext h, tuple_proj]

@[simps!] def each (u : J → E.El A →+ E.El B) : E.El A →+ E.El fun i => J → B i :=
  .mk' (fun x => E.tuple fun j => u j x) fun _ _ => E.tuple_ext (by simp)

end FontaineMazurTheory.Fine.Elements
