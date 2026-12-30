import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Completion
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.MissingLengthAdditivity

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces.OnEven

open Ideals IndexRelabelling Move

local notation "same" => Function.Embedding.refl ℕ

section Injections

variable (f g k : ℕ ↪ ℕ)

theorem both_eq (n : ℕ) : both f g n = if n % 2 = 0 then 2 * f (n / 2) else 2 * g (n / 2) + 1 := rfl

def middle : ℕ ↪ ℕ := join (both even even) (both odd odd) fun m n => by
  simp only [both_eq, even_apply, odd_apply]; split_ifs <;> omega

def regroup : ℕ ↪ ℕ := join (both same even) (odd.trans odd) fun m n => by
  simp only [both_eq, Function.Embedding.trans_apply, even_apply, odd_apply]; split_ifs <;> omega

theorem same_trans : (same).trans f = f := rfl

theorem trans_same : f.trans same = f := rfl

theorem even_middle : even.trans middle = both even even := even_trans_join ..

theorem odd_middle : odd.trans middle = both odd odd := odd_trans_join ..

theorem even_regroup : even.trans regroup = both same even := even_trans_join ..

theorem odd_regroup : odd.trans regroup = odd.trans odd := odd_trans_join ..

variable {f g k}

theorem further (h : f.trans g = k) (m : ℕ ↪ ℕ) : f.trans (g.trans m) = k.trans m := h ▸ rfl

theorem exists_factor (h : ∀ n, ∃ m, g m = f n) : ∃ a : ℕ ↪ ℕ, a.trans g = f := by
  choose a eq using h
  exact ⟨⟨a, fun m n e => f.injective (by rw [← eq, e, eq])⟩, Function.Embedding.ext eq⟩

end Injections

local macro "compose" "[" h:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [trans_assoc, same_trans, trans_same,
  both_trans, even_trans_both, odd_trans_both, even_middle, odd_middle, even_regroup, odd_regroup, further (both_trans _ _ _ _),
  further (even_trans_both _ _), further (odd_trans_both _ _), further even_middle, further odd_middle, further even_regroup,
  further odd_regroup, even_trans_exchange, odd_trans_exchange, further even_trans_exchange, further odd_trans_exchange, $h,*])

theorem exists_common (f : ℕ ↪ ℕ) : ∃ k : ℕ ↪ ℕ, ∀ g, even.trans g = even.trans f → ∃ j, (both same j).trans k = g := by
  let s := (Set.range (even.trans f))ᶜ
  have mem {g} (h : even.trans g = even.trans f) (n) : (odd.trans g) n ∈ s := fun ⟨m, e⟩ =>
    even_ne_odd m n (g.injective ((DFunLike.congr_fun h m).trans e))
  have : Infinite s := (Set.infinite_of_injective_forall_mem (odd.trans f).injective (mem rfl)).to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ s) := nonempty_equiv_of_countable
  refine ⟨join (even.trans f) (e.toEmbedding.trans (.subtype _)) fun m n h => (e n).2 ⟨m, h⟩, fun g h => ?_⟩
  obtain ⟨j, eq⟩ := exists_factor (f := odd.trans g) (g := e.toEmbedding.trans (.subtype _)) fun n =>
    ⟨e.symm ⟨_, mem h n⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  exact ⟨j, natEmbedding_ext_even_odd (by compose [even_trans_join, h]) (by compose [odd_trans_join, eq])⟩

theorem exists_link (f g : ℕ ↪ ℕ) : ∃ u a b c d : ℕ ↪ ℕ,
    (both a b).trans f = (both even even).trans u ∧ (both c d).trans g = (both odd odd).trans u := by
  obtain ⟨u, mono, mem⟩ := Filter.extraction_forall_of_frequently fun n : ℕ => Nat.frequently_atTop_iff_infinite.2
    (Set.infinite_range_of_injective ((if n % 2 = 0 then even else odd).trans (if n / 2 % 2 = 0 then f else g)).injective)
  have key {x y k : ℕ ↪ ℕ} (h : ∀ n, (if y (x n) % 2 = 0 then even else odd) = y ∧ (if y (x n) / 2 % 2 = 0 then f else g) = k) :
      ∃ a : ℕ ↪ ℕ, a.trans (y.trans k) = x.trans (y.trans ⟨u, mono.injective⟩) :=
    exists_factor fun n => by have := mem (y (x n)); rwa [(h n).1, (h n).2] at this
  obtain ⟨a, ha⟩ := @key even even f fun n => ⟨if_pos (by simp), if_pos (by simp)⟩
  obtain ⟨b, hb⟩ := @key even odd f fun n => ⟨if_neg (by simp), if_pos (by simp only [even_apply, odd_apply]; omega)⟩
  obtain ⟨c, hc⟩ := @key odd even g fun n => ⟨if_pos (by simp), if_neg (by simp)⟩
  obtain ⟨d, hd⟩ := @key odd odd g fun n => ⟨if_neg (by simp), if_neg (by simp only [odd_apply]; omega)⟩
  exact ⟨⟨u, mono.injective⟩, a, b, c, d, natEmbedding_ext_even_odd (by compose [ha]) (by compose [hb]), natEmbedding_ext_even_odd (by compose [hc]) (by compose [hd])⟩

variable {Λ : DepthSpace} {G : Ground Λ} {I : Ideals G} {S : G.Sub}

variable (I) in
def fixed : Sublattice I.Lat where
  carrier := {Y | ∀ j, I.rename (both same j) Y = Y}
  supClosed' _ h _ k j := by rw [map_sup, h, k]
  infClosed' _ h _ k j := by rw [map_inf, h, k]

theorem rename_congr (Y : fixed I) {f g : ℕ ↪ ℕ} (h : even.trans f = even.trans g) : I.rename f Y = I.rename g Y := by
  obtain ⟨k, common⟩ := exists_common g
  obtain ⟨a, ha⟩ := common f h
  obtain ⟨b, hb⟩ := common g rfl
  rw [← ha, ← hb, ← I.rename_rename, ← I.rename_rename, Y.2, Y.2]

theorem mem_of_halves {Y : I.Lat} (h : ∀ a b, I.rename (both same (both a b)) Y = Y) : Y ∈ fixed I := fun j => by
  have key a b k : I.rename (both same ((both a b).trans k)) Y = I.rename (both same k) Y := by
    conv_rhs => rw [← h a b, I.rename_rename, both_trans, same_trans]
  obtain ⟨u, a, b, c, d, l, r⟩ := exists_link j same
  rw [← key a b, l, key, ← key odd odd, ← r, trans_same, h]

instance : MetricLattice (fixed I) where
  val Y := val Y.1
  val_sup_add_val_inf Y Z := val_sup_add_val_inf Y.1 Z.1
  dist_eq Y Z := MetricLattice.dist_eq Y.1 Z.1

def restrict (F : LatticeHom I.Lat I.Lat) (h : ∀ j Y, I.rename (both same j) (F Y) = F (I.rename (both same j) Y)) :
    LatticeHom (fixed I) (fixed I) where
  toFun Y := ⟨F Y, fun j => by rw [h, Y.2]⟩
  map_sup' _ _ := Subtype.ext (map_sup F ..)
  map_inf' _ _ := Subtype.ext (map_inf F ..)

theorem coe_restrict (F h) (Y : fixed I) : (restrict F h Y).1 = F Y := rfl

def rename (f : ℕ ↪ ℕ) : LatticeHom (fixed I) (fixed I) := restrict (I.rename (both f same)) fun _ _ => by compose [I.rename_rename]

theorem coe_rename (j f) (Y : fixed I) : (rename f Y).1 = I.rename (both f j) Y := rename_congr Y (by compose [trans_assoc])

theorem rename_middle (f g a b) (Y Z : I.Lat) : I.rename (both (both f g) (both a b)) (I.rename middle (I.mul Y Z)) =
    I.rename middle (I.mul (I.rename (both f a) Y) (I.rename (both g b) Z)) := by
  rw [← I.mul_natural, I.rename_rename, I.rename_rename]
  congr 2
  apply natEmbedding_ext_even_odd <;> compose [trans_assoc]

def mul (Y Z : fixed I) : fixed I := ⟨I.rename middle (I.mul Y Z), mem_of_halves fun a b => by
  have := rename_middle same same a b Y.1 Z.1
  rwa [both_refl, Y.2, Z.2] at this⟩

theorem coe_mul (Y Z : fixed I) : (mul Y Z).1 = I.rename middle (I.mul Y Z) := rfl

theorem rename_left (f g) (S : G.Sub) : (G.rename (both f g)).sub (G.tensor.left S) = G.tensor.left ((G.rename f).sub S) := by
  compose [G.left_eq, G.rename_rename_sub]

open Classical in
def add (S : G.Sub) (Y : fixed I) : fixed I :=
  if h : S.FinDeg then ⟨I.add (G.tensor.left S) Y, fun j => by
    rw [rename_add (G.tensor.finDeg_left h), Y.2, rename_left, G.rename_refl]; rfl⟩ else Y

theorem coe_add (h : S.FinDeg) (Y : fixed I) : (add S Y).1 = I.add (G.tensor.left S) Y := by rw [add, dif_pos h]

theorem loss_mul (Y Z : fixed I) {X : G.Sub} (h : X.FinDeg) :
    I.loss (mul Y Z) (G.tensor.left X) = I.loss (I.mul Y Z) ((G.rename (both even even)).sub X) := by
  rw [← I.loss_rename ((G.rename _).finDeg_sub h) middle, G.rename_rename_sub, G.left_eq, coe_mul]
  congr 4
  apply natEmbedding_ext_even_odd <;> compose [trans_assoc]

theorem both_even_left (S : G.Sub) : (G.rename (both even even)).sub (G.tensor.left S) = G.tensor.left (G.tensor.left S) := by
  compose [G.left_eq, G.rename_rename_sub]

theorem both_even_right (S : G.Sub) : (G.rename (both even even)).sub (G.tensor.right S) = G.tensor.right (G.tensor.left S) := by
  compose [G.left_eq, G.right_eq, G.rename_rename_sub]

variable (I) in
def ideals : Ideals G where
  Lat := fixed I
  orderTop := { top := ⟨⊤, fun _ => rename_top _⟩, le_top Y := le_top (a := Y.1) }
  val_top := I.val_top
  loss Y S := I.loss Y (G.tensor.left S)
  add := add
  val_add h Y := (congrArg val (coe_add h Y)).trans (I.val_add (G.tensor.finDeg_left h) _)
  add_le_iff h := by rw [← Subtype.coe_le_coe, coe_add h]; exact I.add_le_iff (G.tensor.finDeg_left h)
  loss_bot Y := by simp
  loss_top Y := by rw [map_top]; exact I.loss_top _
  loss_mono hS hT le Y := I.loss_mono (G.tensor.finDeg_left hS) (G.tensor.finDeg_left hT) (G.tensor.left_mono le) _
  liouville hS hT Y := by
    simpa only [map_sup, map_inf, G.left_eq, missing_sub _ hS hT] using I.liouville (G.tensor.finDeg_left hS) (G.tensor.finDeg_left hT) Y
  exists_span hS hT span := by
    obtain ⟨Y, a, b, c⟩ := I.exists_span hS hT span
    rw [G.left_eq]
    exact ⟨⟨I.rename even Y, fun j => by compose [I.rename_rename]⟩, (I.loss_rename hS ..).trans a, (I.loss_rename hT ..).trans b,
      (val_rename ..).trans c⟩
  rename := rename
  rename_refl Y := Subtype.ext (Y.2 _)
  rename_rename f g Y := Subtype.ext (by compose [coe_rename same, I.rename_rename])
  loss_rename h f Y := by rw [coe_rename same, ← rename_left f same, I.loss_rename (G.tensor.finDeg_left h)]
  mul := mul
  sup_mul X Y Z := Subtype.ext (by simp only [coe_mul, Sublattice.coe_sup, I.sup_mul, map_sup])
  mul_top Y := Subtype.ext <| show I.rename middle (I.mul Y ⊤) = _ by compose [I.mul_top, I.rename_rename, coe_rename even]
  mul_natural f g Y Z := Subtype.ext ((coe_rename (both same same) ..).trans (rename_middle ..))
  mul_comm Y Z := Subtype.ext <| by
    rw [coe_rename exchange, coe_mul, coe_mul, ← I.mul_comm Y Z, I.rename_rename, I.rename_rename]
    congr 2
    apply natEmbedding_ext_even_odd <;> compose [trans_assoc]
  mul_assoc {h} a b c X Y Z := Subtype.ext <| by
    have l := I.mul_natural middle same (I.mul X Y) Z
    have r := I.mul_natural same middle X (I.mul Y Z)
    rw [I.rename_refl] at l r
    simp only [coe_rename h, coe_mul]
    rw [← l, ← r, ← I.mul_assoc a b c]
    simp only [I.rename_rename]
    have a' := further a
    have b' := further b
    simp only [trans_assoc] at a b a' b'
    congr 2
    refine natEmbedding_ext_even_odd (natEmbedding_ext_even_odd ?_ ?_) ?_ <;> compose [a, b, c, a', b', further c]
  loss_mul_inf hS hT Y Z := by
    rw [loss_mul _ _ (by finite_degree), map_inf, both_even_left, both_even_right, I.loss_mul_inf (by finite_degree) (by finite_degree)]
    simp
  loss_mul_sup hS hT Y Z := by
    iterate 4 rw [loss_mul _ _ (by finite_degree)]
    rw [map_inf, map_sup, both_even_left, both_even_right, I.loss_mul_sup (by finite_degree) (by finite_degree)]
  exists_perm P := by
    obtain ⟨p, one, comp, ren, prod, len⟩ := I.exists_perm P
    refine ⟨fun g => restrict (p (pushPerm even g)) fun _ _ => by compose [ren, pushPerm_pushPerm], fun Y => Subtype.ext ?_,
      fun g k Y => Subtype.ext ?_, fun f g Y => Subtype.ext ?_, fun g Y Z => Subtype.ext ?_, fun {S} h g Y => ?_⟩
    · rw [coe_restrict, map_one, one]
    · simp only [coe_restrict, map_mul, comp]
    · compose [coe_restrict, coe_rename same, ren, pushPerm_pushPerm]
    · simp only [coe_restrict, coe_mul, ← prod]; compose [ren, pushPerm_pushPerm]
    · rw [coe_restrict, ← len (G.tensor.finDeg_left h) (pushPerm even g) Y, G.left_eq]
      exact congrArg (I.loss _ <| ·.sub S) (P.perm_trans_rename even g)
  exists_source Y ε pos := by
    obtain ⟨B, M, hB, hM, span, inside, len⟩ := I.exists_source Y ε pos
    obtain ⟨C, compl, hC⟩ := hB.exists_compl
    have f := G.tensor.finDeg_right hB.1.1
    have eq : G.tensor.right ((G.rename odd).sub B) = (G.rename regroup).sub (G.tensor.right B) := by
      compose [G.right_eq, G.rename_rename_sub]
    refine ⟨(G.rename odd).sub B, (G.rename regroup).sub M, ⟨(G.rename odd).degGE_sub hB.1, by simpa using hB.val_lt, _,
      compl.map (G.rename odd).sub, (G.rename odd).degGE_sub hC⟩, by finite_degree, by rw [eq, ← map_sup, span, map_top], ?_, ?_⟩
    · have moved : (rename even Y).1 = I.rename even (I.rename regroup (I.rename even Y)) := by
        rw [I.rename_rename, I.rename_rename]; exact rename_congr Y (by compose [trans_assoc])
      rwa [eq, coe_add (by finite_degree), moved, G.left_eq, ← rename_add (by finite_degree), ← rename_add f,
        I.loss_rename (by finite_degree), I.loss_rename hM, Embedding.val_sub]
    · rwa [eq, missing_sub _ hM f, Embedding.val_sub]

theorem descend {Y : fixed I} (h : ∀ f, even.trans f = even → rename f Y = Y) : ∃ Y', rename even Y' = Y := by
  have mem : I.rename regroup Y ∈ fixed I := mem_of_halves fun a b => by
    conv_rhs => rw [← h (both same a) (by compose [trans_assoc]), coe_rename b]
    rw [I.rename_rename, I.rename_rename]
    congr 2
    apply natEmbedding_ext_even_odd <;> compose [trans_assoc]
  refine ⟨⟨_, mem⟩, Subtype.ext ((isometry_rename regroup).injective ?_)⟩
  rw [coe_rename same, I.rename_rename, rename_congr ⟨_, mem⟩ (g := same) (by compose [trans_assoc]), I.rename_refl]

theorem isClosed_fixed : _root_.IsClosed (fixed I : Set I.Lat) := by
  change _root_.IsClosed {Y | ∀ j, _}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_eq (isometry_rename _).continuous continuous_id

end OnEven

theorem Ideals.exists_isClosed {Λ : DepthSpace} {G : Ground Λ} (I : Ideals G) : ∃ J : Ideals G, J.IsClosed :=
  let ⟨J, _⟩ := I.exists_complete
  ⟨OnEven.ideals J, (OnEven.isClosed_fixed (I := J)).completeSpace_coe, OnEven.descend⟩

end FontaineMazurTheory.Local.NewPlaces
