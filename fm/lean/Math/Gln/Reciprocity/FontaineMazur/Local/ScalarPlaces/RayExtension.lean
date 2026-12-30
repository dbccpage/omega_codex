import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Place.Bundle
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Place.LatticeProduct
import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Ground

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

variable {Λ : DepthSpace} {G : Ground Λ}

namespace Place

open IndexRelabelling

variable {D : Place G}

theorem mul_le_mul {x y x' y' : D.New} (h : x ≤ x') (k : y ≤ y') : mul x y ≤ mul x' y' :=
  ((isShift_mul_left y).mono h).trans ((isShift_mul_right x').mono k)

theorem mul_shift_one (s t : ℝ) : mul (shift s D.one) (shift t D.one) = shift (s + t) D.one := by
  rw [twist_mul, mul_twist, one_mul_one, ← shift_shift]

@[simps] def Lat.mul (Y Z : D.Lat) : D.Lat := ⟨G.tensor.lat Y.old Z.old, Place.mul Y.new Z.new,
  let ⟨s, h⟩ := Y.above; let ⟨t, k⟩ := Z.above; ⟨_, (mul_shift_one s t).ge.trans (mul_le_mul h k)⟩,
  let ⟨s, h⟩ := Y.below; let ⟨t, k⟩ := Z.below; ⟨_, (mul_le_mul h k).trans (mul_shift_one s t).le⟩⟩

variable (D) in
def tensor : Tensor D.bundle D.bundle D.bundle where
  left := G.tensor.left
  right := G.tensor.right
  val_inf := G.tensor.val_inf
  lat := Lat.mul
  lat_o := Lat.ext G.tensor.lat_o one_mul_one
  inf_lat _ _ _ := Lat.ext (G.tensor.inf_lat ..) (inf_mul ..)
  lat_inf _ _ _ := Lat.ext (G.tensor.lat_inf ..) (mul_inf ..)
  vadd_lat _ _ _ := Lat.ext (G.tensor.vadd_lat ..) (twist_mul ..)
  lat_vadd _ _ _ := Lat.ext (G.tensor.lat_vadd ..) (mul_twist ..)
  val_lat := show ∀ Y Z : D.Lat, val (Y.mul Z) = G.dim * val Y + G.dim * val Z by intro Y Z; simp [Lat.val_eq]; ring
  cut_left S _ _ Z := Lat.ext (G.tensor.cut_left ..) (map_cut (isShift_mul_left Z.new) (vol_mul_left · Z.new S) ..)
  cut_right T Y _ _ := Lat.ext (G.tensor.cut_right ..) (map_cut (isShift_mul_right Y.new) (vol_mul_right Y.new · T) ..)
  finDeg_left := G.tensor.finDeg_left
  finDeg_right := G.tensor.finDeg_right
  lat_deg_inf := by
    have key (Y Z : D.Lat) (S T : G.Sub) (hS : S.FinDeg) (hT : T.FinDeg) :
        (Y.mul Z).old.deg (G.tensor.left S ⊓ G.tensor.right T) + vol (Y.mul Z).new (G.tensor.left S ⊓ G.tensor.right T) =
          val T * (Y.old.deg S + vol Y.new S) + val S * (Z.old.deg T + vol Z.new T) := by
      rw [Lat.mul_old, Lat.mul_new, G.tensor.lat_deg_inf _ _ hS hT, vol_mul_inf hS hT]; ring
    simp only [← deg_eq] at key
    exact key
  lat_deg_sup Y Z S T hS hT := by
    refine ((congrArg₂ _ (deg_eq ..) (deg_eq ..)).trans (add_add_add_comm ..)).trans
      (.trans ?_ ((congrArg₂ _ (deg_eq ..) (deg_eq ..)).trans (add_add_add_comm ..)).symm)
    exact congrArg₂ _ (G.tensor.lat_deg_sup Y.old Z.old hS hT) (vol_mul_sup hS hT Y.new Z.new)
  lat_slopesLE {Y Z} _ _ _ _ _ _ h k := (slopesLE_iff (Lat.mul Y Z)).2 (slopesLE_mul ((slopesLE_iff Y).1 h) ((slopesLE_iff Z).1 k))

namespace Symmetry

variable (s : D.Symmetry)

def KeepsSlopes : Prop := ∀ ⦃Y : G.Lat⦄ ⦃x : D.New⦄ ⦃S' S a⦄, SlopesLE (fun X => Y.deg X + vol x X) S' S a →
  SlopesLE (fun X => (s.old.lat Y).deg X + vol (s.new x) X) (s.old.sub S') (s.old.sub S) a

variable {s} in
theorem KeepsSlopes.of_comp {t u : D.Symmetry} (h : u.KeepsSlopes) (old : u.old = s.old.trans t.old)
    (map : ∀ Y, t.map (s.map Y) = u.map Y) : s.KeepsSlopes := fun Y x S' S a le => by
  have k := h le
  simp only [old, ← new_comp map, Embedding.trans_sub, Embedding.trans_lat] at k
  have fin := s.old.finDeg_sub le.2
  refine ⟨OrderHomClass.mono _ le.1, fin, s.old.finDeg_sub le.3, fun hX lo hi => ?_⟩
  simpa only [t.old.lat_deg_sub _ hX, t.old.lat_deg_sub _ fin, t.vol_new, t.old.val_sub] using
    k.bound (t.old.finDeg_sub hX) (OrderHomClass.mono _ lo) (OrderHomClass.mono _ hi)

def lat (Y : D.Lat) : D.Lat := ⟨s.old.lat Y.old, s.new Y.new, Y.above.imp fun _ h => by simpa using s.isShift_new.mono h,
  Y.below.imp fun _ h => by simpa using s.isShift_new.mono h⟩

def embedding (h : s.KeepsSlopes) : Embedding D.bundle D.bundle where
  sub := s.old.sub
  lat := ⟨⟨s.lat, fun _ _ => Lat.ext (map_sup s.old.lat ..) (s.isShift_new.sup ..)⟩,
    fun _ _ => Lat.ext (map_inf s.old.lat ..) (s.isShift_new.inf ..)⟩
  val_sub := s.old.val_sub
  val_lat Y := congrArg₂ (· + ·) (s.old.val_lat Y.old) (s.val_new Y.new)
  lat_o := Lat.ext s.old.lat_o s.new_one
  lat_vadd _ _ := Lat.ext (s.old.lat_vadd ..) (s.new_twist ..)
  lat_cut S _ _ := Lat.ext (s.old.lat_cut ..) (map_cut s.isShift_new (fun x => (s.vol_new x S).trans (add_zero _).symm) ..).symm
  finDeg_sub := s.old.finDeg_sub
  deg_sub := s.old.deg_sub
  lat_slopesLE {Y} _ _ _ k := (slopesLE_iff (s.lat Y)).2 (h ((slopesLE_iff Y).1 k))

variable {s} {t u v : D.Symmetry} {hs : s.KeepsSlopes} {ht : t.KeepsSlopes} {hu : u.KeepsSlopes} {hv : v.KeepsSlopes}

theorem embedding_eq_refl (old : s.old = .refl _) (map : ∀ Y, s.map Y = Y) : s.embedding hs = .refl _ :=
  Embedding.ext (congrArg Embedding.sub old :) (LatticeHom.ext fun Y => Lat.ext (congrArg (·.lat Y.old) old) (new_eq_self map _))

theorem embedding_eq_trans (old : u.old = s.old.trans t.old) (map : ∀ Y, t.map (s.map Y) = u.map Y) :
    u.embedding hu = (s.embedding hs).trans (t.embedding ht) :=
  Embedding.ext (congrArg Embedding.sub old :) (LatticeHom.ext fun Y => Lat.ext (congrArg (·.lat Y.old) old) (new_comp map _).symm)

theorem trans_eq_trans (old : s.old.trans t.old = u.old.trans v.old) (map : ∀ Y, t.map (s.map Y) = v.map (u.map Y)) :
    (s.embedding hs).trans (t.embedding ht) = (u.embedding hu).trans (v.embedding hv) :=
  Embedding.ext (congrArg Embedding.sub old :) (LatticeHom.ext fun Y => Lat.ext (congrArg (·.lat Y.old) old) (new_square map _))

end Symmetry

variable (D)

theorem keepsSlopes_renamed (f : ℕ ↪ ℕ) : (D.renamed f).KeepsSlopes := by
  obtain ⟨g, eq⟩ := PreGround.exists_trans_eq_even f
  refine .of_comp (t := D.renamed g) (u := D.renamed (f.trans g)) (fun Y x S' S a h => ?_) (G.rename_trans f g) (D.I.rename_rename f g)
  have whole : SlopesLE (fun X => G.o.deg X + vol D.one X) ⊥ ⊤ 0 := ⟨bot_le, .bot, .top, fun hX _ _ => by
    simpa using Bundle.IsNeutral.deg_nonpos hX⟩
  simpa [eq, mul_unit, G.lat_unit, G.left_eq] using slopesLE_mul h whole

def ground : Ground (Plus.space Λ) where
  toBundle := D.bundle
  isNeutral := ⟨G.isNeutral.1, G.isNeutral.2⟩
  dim_eq := G.dim_eq
  rename f := (D.renamed f).embedding (D.keepsSlopes_renamed f)
  rename_refl := Symmetry.embedding_eq_refl G.rename_refl D.I.rename_refl
  rename_trans f g := Symmetry.embedding_eq_trans (G.rename_trans f g) (D.I.rename_rename f g)
  tensor := D.tensor
  left_eq := G.left_eq
  right_eq := G.right_eq
  lat_unit _ := Lat.ext (G.lat_unit _) (mul_unit _)
  lat_natural {f g h} l r Y Z := by
    obtain rfl : h = Move.both f g := Move.natEmbedding_ext_even_odd (by simpa) (by simpa)
    exact Lat.ext (G.lat_natural l r ..) (new_mul (s := D.renamed _) (t := D.renamed f) (u := D.renamed g) (D.I.mul_natural f g) ..)
  lat_comm {h} l r Y Z := by
    obtain rfl : h = Move.exchange := Move.natEmbedding_ext_even_odd (by simpa) (by simpa)
    exact Lat.ext (G.lat_comm l r ..) (exchange_mul ..)
  lat_assoc {h} l m r _ _ _ := Lat.ext (G.lat_assoc l m r ..) (regroup_mul (s := D.renamed h) (D.I.mul_assoc l m r) ..)
  exists_constants n pos := (G.exists_constants n pos).imp fun _ h V => ⟨(h V).1, (h V).2.1, (h V).2.2⟩

def baseChange : BaseChange (Plus.of Λ) G.toBundle D.bundle where
  sub := .id G.Sub
  lat := ⟨⟨Lat.of D, fun _ _ => Lat.ext rfl (sup_idem _).symm⟩, fun _ _ => Lat.ext rfl (inf_idem _).symm⟩
  val_sub _ := rfl
  val_lat _ := add_eq_left.2 val_one
  lat_o := rfl
  lat_vadd _ _ := Lat.ext rfl (shift_zero _).symm
  lat_cut _ _ _ := Lat.ext rfl (cut_self ..).symm
  finDeg_sub := id
  deg_sub _ := rfl
  lat_slopesLE {Y S' S _} h := (slopesLE_iff (Lat.of D Y) (S' := S') (S := S)).2 (by simpa using h)

theorem carries (s : D.Symmetry) (h) : D.baseChange.Carries s.old (s.embedding h) := ⟨fun _ => rfl, fun _ => Lat.ext rfl s.new_one.symm⟩

def extension : G.Extension D.ground (Plus.of Λ) where
  toBaseChange := D.baseChange
  rename f := D.carries (D.renamed f) (D.keepsSlopes_renamed f)
  tensor_lat _ _ := Lat.ext rfl one_mul_one.symm
  exists_perms P := by
    obtain ⟨σ, one, comp, square, prod, loss⟩ := D.I.exists_perm P
    let s g : D.Symmetry := ⟨P.perm g, σ g, (loss · g), _, prod g⟩
    have keeps g : (s g).KeepsSlopes := (D.keepsSlopes_renamed (.refl ℕ)).of_comp (t := s g⁻¹)
      (by simp [s, ← P.perm_mul, P.perm_one]) (by simp [s, comp, one])
    have lat g x y : (s (pushPerm even g)).new (mul x y) = mul ((s g).new x) y := by
      rw [new_mul (t := s g) (u := s 1) (by simp [s, prod, one]), Symmetry.new_eq_self (s := s 1) one]
    exact ⟨{ perm g := (s g).embedding (keeps g)
             perm_one := Symmetry.embedding_eq_refl P.perm_one one
             perm_mul g k := Symmetry.embedding_eq_trans (P.perm_mul g k) (comp g k)
             perm_trans_rename f g := Symmetry.trans_eq_trans (ht := D.keepsSlopes_renamed f) (hu := D.keepsSlopes_renamed f)
               (P.perm_trans_rename f g) (square f g)
             perm_right := P.perm_right
             perm_lat g _ _ := Lat.ext (P.perm_lat g ..) (lat g ..) }, fun g => D.carries (s g) _⟩

end Place

theorem Ideals.Ray.exists_extension {I : Ideals G} (r : I.Ray) (desc : Descends G) (closed : I.IsClosed) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (e : G.Extension G' φ) (ω : Λ'), size ω = 1 ∧
      (∀ δ : Λ, 0 ≤ δ → φ δ ⊓ ω = 0) ∧ ∀ {t : ℝ} {S T : G.Sub}, 0 ≤ t → S.FinDeg → T.FinDeg →
      lengthMod (t • ω) (e.sub S) (e.sub T) = I.loss (I.add T (r t)) S := by
  let D : Place G := ⟨I, r, closed, desc⟩
  refine ⟨_, _, _, D.extension, Plus.mk 0 1, add_eq_right.2 (size_zero (Λ := Λ)),
    fun δ h => Plus.ext (inf_of_le_right h) (min_eq_left zero_le_one), fun {t S T} ht hS hT => ?_⟩
  rw [show t • Plus.mk (0 : Λ) 1 = Plus.mk 0 t from Plus.ext (smul_zero t) (mul_one t)]
  have new := D.relVal_cut_cut hS hT (.of t)
  rw [Drop.amount_of, max_eq_left ht] at new
  have key := Place.Lat.relVal_red (D := D) (Plus.mk 0 t) S T
  rw [show Plus.old (Plus.mk (0 : Λ) t) = 0 from rfl, show Plus.new (Plus.mk (0 : Λ) t) = t from rfl, lengthMod_zero, zero_add, new] at key
  exact key

end FontaineMazurTheory.Local.NewPlaces
