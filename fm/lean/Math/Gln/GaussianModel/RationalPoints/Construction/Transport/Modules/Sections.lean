import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Defs
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Operators

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Modules
variable {k : Type} [Field k] [Ground k] {F G : Type} [Finite F] [Finite G] {L : Lin} [Ranked L] [Module k L.M] [Linear k L]
  {K : Class L} [K.HasScalars k] {ξ η : LineBundle (M k)} {T U : Finset (Tors k)} {v : Tors k → L.M}

instance [CharZero k] : Infinite (Tors k) := not_finite_iff_infinite.1 fun _ => by
  have := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (show torsion k (Nat.card (Tors k) + 1) ≤ AddCommGroup.torsion (M k) from
    fun p h => isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, Nat.succ_pos _, h⟩))
  rw [card_torsion] at this; nlinarith

namespace Values
variable (S : Values k L)

abbrev on (ξ : LineBundle (M k)) (T : Finset (Tors k)) : L.Sub T := S ξ fun i : T => i

def sec (ξ : LineBundle (M k)) : Submodule k (Tors k → L.M) where
  carrier := {v | ∀ T, (fun i : T => v i) ∈ S.on ξ T}
  zero_mem' _ := fun_zero_mem _
  add_mem' a b T := add_mem (a T) (b T)
  smul_mem' c _ a T := Lin.Sub.smul_mem _ c (a T)

omit [Linear k L] in
theorem eq_map (ξ) {z : F → Tors k} (h : ∀ i, z i ∈ T) : S ξ z = (S.on ξ T).map (.pull fun i => ⟨z i, h i⟩) := S.comp ξ (fun i : T => i) fun i => ⟨z i, h i⟩

omit [Ground k] in
theorem exists_finset (z : F → Tors k) (U : Finset (Tors k)) : ∃ T, U ⊆ T ∧ ∀ i, z i ∈ T := by
  classical exact ⟨U ∪ (Set.finite_range z).toFinset, by simp⟩

variable {S}

theorem mem_of_sec (h : v ∈ S.sec ξ) (z : F → Tors k) : (fun i => v (z i)) ∈ S ξ z :=
  let ⟨T, _, m⟩ := exists_finset z ∅; (S.eq_map ξ m).ge ⟨_, h T, by simp⟩

theorem mul_mem {f} (h : v ∈ S.sec ξ) (m : f ∈ η.sec) : (fun z : Tors k => f z • v z) ∈ S.sec (ξ * η) := fun T => S.mul m (h T)

omit [Linear k L] in
theorem rk_on (S : Values k L) (p : 0 < ξ.deg) (l : ξ.deg ≤ T.card) : rk (S.on ξ T) = ξ.deg := by
  obtain ⟨a, e⟩ := Int.eq_ofNat_of_zero_le p.le
  simpa [e] using S.rk_eq (F := T) e (by omega) Subtype.val_injective (by simp; omega)

omit [Linear k L] [K.HasScalars k] in
theorem ValuesInClass.on (h : S.ValuesInClass K) (p : 0 < ξ.deg) (l : ξ.deg ≤ T.card) : K (S.on ξ T) :=
  let ⟨_, e⟩ := Int.eq_ofNat_of_zero_le p.le; h e (by omega) Subtype.val_injective (by simp; omega)

omit [Linear k L] in
private theorem determined (p : 0 < ξ.deg) (l : ξ.deg ≤ T.card) (s : T ⊆ U) {x y} (h : x ∈ S.on ξ U) (h' : y ∈ S.on ξ U)
    (e : ∀ i : T, x ⟨i, s i.2⟩ = y ⟨i, s i.2⟩) : x = y := by
  have := rk_exact (.pull fun i : T => (⟨i, s i.2⟩ : U)) (S.on ξ U)
  rw [← S.eq_map ξ fun i : T => s i.2, S.rk_on p l, S.rk_on p (l.trans (mod_cast Finset.card_le_card s)), add_eq_right, rk_eq_zero] at this
  exact sub_eq_zero.1 (mem_bot.1 (this.le (mem_inf.2 ⟨sub_mem h h', by simp [e, ← Pi.zero_def]⟩)))

theorem eq_zero (h : v ∈ S.sec ξ) (p : 0 < ξ.deg) (l : ξ.deg ≤ T.card) (e : ∀ z ∈ T, v z = 0) (z) : v z = 0 := by
  classical exact congrFun (determined p l (T.subset_insert z) (h _) (zero_mem _) fun i => e i i.2) ⟨z, by simp⟩

theorem exists_sec (S : Values k L) (p : 0 < ξ.deg) (l : ξ.deg = T.card) (x : T → L.M) : ∃ v ∈ S.sec ξ, ∀ i : T, v i = x i := by
  classical
  have t : S.on ξ T = ⊤ := eq_of_le_of_rk_le le_top (by simp [S.rk_on p l.le, l])
  have a U (s : T ⊆ U) : ∃ y ∈ S.on ξ U, ∀ i : T, y ⟨i, s i.2⟩ = x i := by
    simpa only [mem_map, Mat.pull_app, funext_iff] using (S.eq_map ξ fun i : T => s i.2).le (t.ge (mem_top (x := x)))
  choose y m e using a
  refine ⟨fun z => y _ (T.subset_insert z) ⟨z, by simp⟩, fun U => ?_, fun i => e _ _ i⟩
  refine (S.eq_map (T := T ∪ U) ξ fun i : U => by simp).ge ⟨_, m _ Finset.subset_union_left, funext fun z => ?_⟩
  have s (i : (insert z.1 T : Finset _)) : i.1 ∈ T ∪ U := by have := i.2; grind
  simpa using congrFun (determined p l.le (T.subset_insert z.1) ((S.eq_map ξ s).ge ⟨_, m _ Finset.subset_union_left, rfl⟩) (m _ (T.subset_insert z.1))
    fun i => by simp only [Mat.pull_app]; exact (e _ _ i).trans (e _ _ i).symm) ⟨z, by simp⟩

variable [CharZero k]

theorem exists_card (p : 0 < ξ.deg) : ∃ T : Finset (Tors k), ξ.deg = T.card := (Infinite.exists_subset_card_eq _ ξ.deg.toNat).imp (by omega)

theorem mem_iff (p : 0 < ξ.deg) {z : F → Tors k} {x} : x ∈ S ξ z ↔ ∃ v ∈ S.sec ξ, (fun i => v (z i)) = x := by
  refine ⟨fun h => ?_, fun ⟨v, m, e⟩ => e ▸ mem_of_sec m z⟩
  obtain ⟨T, l⟩ := exists_card p
  obtain ⟨U, s, m⟩ := exists_finset z T
  obtain ⟨y, n, rfl⟩ := (S.eq_map ξ m).le h
  obtain ⟨v, h, e⟩ := S.exists_sec p l fun i => y ⟨i, s i.2⟩
  exact ⟨v, h, by simp [← determined p l.le s (h U) n e]⟩

open Classical in
theorem ValuesInClass.exists_lagrange (h : S.ValuesInClass K) (p : 0 < ξ.deg) (l : ξ.deg = T.card) (j : T) :
    ∃ u : Tors k → Module.End k L.M, (∀ z, u z ∈ ops k K) ∧ (∀ x, (u · x) ∈ S.sec ξ) ∧ ∀ i : T, u i = if i = j then 1 else 0 := by
  choose v m e using fun x => S.exists_sec p l fun i => if i = j then x else 0
  have g z : ∃ u ∈ ops k K, ∀ x, u x = v x z := by
    let a (i : T) : (insert z T : Finset _) := ⟨i, by simp⟩
    let R := (S.on ξ (insert z T) ⊓ ker (.pull fun i : {i // i ≠ j} => a i)).map (.pull (Sum.elim (fun _ : Unit => a j) fun _ : Unit => ⟨z, by simp⟩))
    have g : IsGraph R (v · z) := fun x => by
      simp only [R, mem_map, mem_inf, mem_iff p]
      constructor
      · rintro ⟨_, ⟨⟨w, n, rfl⟩, o⟩, rfl⟩
        simp only [mem_comap, mem_bot, Mat.pull_app, funext_iff] at o ⊢
        refine sub_eq_zero.1 (eq_zero (sub_mem n (m (w j))) p l.le (fun i s => ?_) z)
        simp only [Pi.sub_apply, e _ ⟨i, s⟩]
        split_ifs with q
        exacts [by simp [← q], by simpa using o ⟨_, q⟩]
      · exact fun q => ⟨_, ⟨⟨_, m (x (.inl ())), rfl⟩, by simp only [mem_comap, mem_bot, Mat.pull_app]; ext i; simp [a, e, i.2]⟩, by ext (_ | _) <;> simp [a, e, q]⟩
    let F : L.Map Unit Unit := ⟨fun x i => v (x i) z, R, fun x y => by simp [Lin.Sub.Rel, g _, funext_iff, Unique.forall_iff, eq_comm]⟩
    have r : F.graph = R := by ext x; rw [Lin.Map.mem_graph, g, funext_iff, Unique.forall_iff]; exact eq_comm
    have := h.on p (l.le.trans (mod_cast Finset.card_le_card (T.subset_insert z)))
    exact ⟨IsGraph.toEnd k (x := AddMonoidHom.mk' (v · z) fun a b => congrFun (map_add F (fun _ => a) fun _ => b) ()) g, ⟨F, by rw [Class.HasMap, r]; unfold R; in_class, fun _ => by rfl⟩, fun _ => by rfl⟩
  choose u o q using g
  exact ⟨u, o, by simpa only [q] using m, fun i => by ext; simp [q, e, DFunLike.ite_apply]⟩

variable (S K) in
structure OpSec (ξ : LineBundle (M k)) (u : Tors k → Module.End k L.M) : Prop where
  op (z) : u z ∈ ops k K
  mem (x) : (u · x) ∈ S.sec ξ

theorem ValuesInClass.interpolate (h : S.ValuesInClass K) (p : 0 < ξ.deg) (l : U.card ≤ ξ.deg) {g : Tors k → Module.End k L.M} (m : ∀ z, g z ∈ ops k K) :
    ∃ u, S.OpSec K ξ u ∧ ∀ z ∈ U, u z = g z := by
  obtain ⟨T, s, c⟩ := Infinite.exists_superset_card_eq U ξ.deg.toNat (by omega)
  choose u o n e using h.exists_lagrange (T := T) p (by omega)
  refine ⟨fun z => ∑ j, u j z * g j, ⟨fun z => sum_mem fun j _ => MulMemClass.mul_mem (o j z) (m j), fun x => ?_⟩, fun z a => by simp [e _ ⟨z, s a⟩]⟩
  convert sum_mem (t := .univ) fun j _ => n j (g j x); simp

omit [CharZero k]

def gen (S : Values k L) : Class L where
  Mem X := ∀ K : Class L, K.HasScalars k → S.ValuesInClass K → K X
  top K _ _ := K.top
  inf a b K s h := K.inf (a K s h) (b K s h)
  map a K s h := K.map (a K s h)
  comap a K s h := K.comap (a K s h)

instance : S.gen.HasScalars k := ⟨fun a K _ _ => K.scalar a⟩

theorem in_gen (S : Values k L) : S.ValuesInClass S.gen := fun e p j l _ _ h => h e p j l

theorem ValuesInClass.gen_le (h : S.ValuesInClass K) : S.gen ≤ K := fun _ _ _ m => m K inferInstance h

end Values

variable (k L) in
structure Modules.Gauge where
  toFun : Tors k → Module.End k L.M
  op (z) : toFun z ∈ ops k (⊤ : Class L)
  inj (z) : Function.Injective (toFun z)

namespace Modules.Gauge
variable (c d : Gauge k L)

instance : CoeFun (Gauge k L) fun _ => Tors k → Module.End k L.M := ⟨toFun⟩

@[simps] def mul : Gauge k L := ⟨fun z => c z * d z, fun z => mul_mem (c.op z) (d.op z), fun z => (c.inj z).comp (d.inj z)⟩
@[simps] def pull (n : ℕ) : Gauge k L := ⟨fun z => c (n • z), fun _ => c.op _, fun _ => c.inj _⟩

def map (z : F → Tors k) : L.Map F F := (exists_diagonal fun i => c.op (z i)).choose

omit [Ground k] [Ranked L] in
@[simp] theorem map_apply (z : F → Tors k) (x) : c.map z x = fun i => c (z i) (x i) := (exists_diagonal fun i => c.op (z i)).choose_spec.2 x

omit [Ground k] in
theorem bijective (z : F → Tors k) : Function.Bijective (c.map z) :=
  have j : Function.Injective (c.map z) := fun x y h => funext fun i => c.inj (z i) (by simpa using congrFun h i)
  ⟨j, (Lin.Map.injective_iff_surjective _ rfl).1 j⟩

end Modules.Gauge

namespace Values
variable (S : Values k L) (c : Gauge k L)

def gauge : Values k L where
  toFun ξ _ _ z := (c.map z).preimage (S ξ z)
  comp ξ _ _ _ _ z e := by
    ext x
    simp only [Lin.Map.mem_preimage, S.comp ξ z e, mem_map]
    rw [(c.bijective z).2.exists]
    simp [funext_iff, (c.inj _).eq_iff]
  mul h m := by simp only [Lin.Map.mem_preimage] at *; simpa using S.mul h m
  rk_eq {ξ _ _ _ z} e p j l := by
    rw [← S.rk_eq e p j l, ← Lin.Map.rk_image_eq (f := c.map z) _ (c.bijective z).1]
    congr; ext x; obtain ⟨x, rfl⟩ := (c.bijective z).2 x
    simp only [Lin.Map.mem_image, Lin.Map.mem_preimage, (c.bijective z).1.eq_iff, exists_eq_right]

variable {S c}

theorem mem_gauge {z : F → Tors k} {x} : x ∈ S.gauge c ξ z ↔ (fun i => c (z i) (x i)) ∈ S ξ z := by simp [gauge]

theorem mem_sec_gauge : v ∈ (S.gauge c).sec ξ ↔ (fun z => c z (v z)) ∈ S.sec ξ := forall_congr' fun _ => mem_gauge

theorem ValuesInClass.gauge (h : S.ValuesInClass K) (m : ∀ z, c z ∈ ops k K) : (S.gauge c).ValuesInClass K := fun {ξ _ _ _ z} e p j l => by
  obtain ⟨F, m, q⟩ := Modules.exists_diagonal fun i => m (z i)
  obtain rfl : F = c.map z := Lin.Map.ext (by simpa)
  exact m.preimage (h e p j l)

end Values
end GaussianFoundations.Points.Construction
