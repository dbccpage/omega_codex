import Gln.Reciprocity.FontaineMazur.Extension.Symmetry
import Gln.Reciprocity.FontaineMazur.Extension.Substructure

noncomputable section

open Set MetricLattice Discrete

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {φ : DepthHom Λ Λ'}

theorem BaseChange.isNeutral_target {E : Bundle Λ} {F : Bundle Λ'} [E.IsNeutral] (b : BaseChange φ E F) :
    F.IsNeutral := by
  have := b.lat_slopesLE (Y := E.o) (Bundle.Lat.o_deg (E := E) ▸ SlopesLE.of_neutral .top)
  simp only [map_top, map_bot] at this
  exact ⟨by simpa using b.deg_sub .top, fun h => by simpa using this.bound h bot_le le_top⟩

namespace Ground

namespace Symmetry

variable [P : G.Perms] (f : ℕ ↪ ℕ) (g k : LocalPerm)

theorem rename_trans_perm {f f' : ℕ ↪ ℕ} (h : ∀ m n, f m ≠ f' n) (g) :
    (G.rename f').trans (P.perm (pushPerm f g)) = G.rename f' := by
  have base : (G.rename IndexRelabelling.odd).trans (P.perm (pushPerm IndexRelabelling.even g)) = G.rename IndexRelabelling.odd := by
    ext X
    · simpa [right_eq] using P.perm_right g X
    · simpa [unit_lat] using P.perm_lat g G.o X
  have := congrArg (G.rename IndexRelabelling.odd).trans (P.perm_trans_rename (IndexRelabelling.join f f' h) (pushPerm IndexRelabelling.even g))
  have assoc (a b c : Embedding G.toBundle G.toBundle) : a.trans (b.trans c) = (a.trans b).trans c := rfl
  rwa [assoc, assoc, base, ← G.rename_trans, pushPerm_pushPerm, IndexRelabelling.odd_trans_join, IndexRelabelling.even_trans_join,
    eq_comm] at this

@[simps] def perm : G.Symmetry where
  map := P.perm g
  wide := P.perm (pushPerm IndexRelabelling.even g)
  wide_left S := G.left_eq ▸ (congrArg (·.sub S) (P.perm_trans_rename _ g)).symm
  wide_lat _ := P.perm_lat ..
  wide_right := P.perm_right g
  wide_rename f S := by
    have := congrArg (·.sub S) (P.perm_trans_rename (IndexRelabelling.sides (.refl ℕ) f) (pushPerm IndexRelabelling.even g))
    rw [pushPerm_pushPerm, IndexRelabelling.even_trans_sides] at this
    exact this.symm

theorem perm_one : (perm 1 : G.Symmetry) = 1 := by ext1 <;> simp [P.perm_one]

theorem perm_mul : (perm (g * k) : G.Symmetry) = perm g * perm k := by ext1 <;> simp [P.perm_mul]

theorem rename_mul_perm : (rename f * perm g : G.Symmetry) = perm (pushPerm f g) * rename f := by
  ext1 <;> simp [P.perm_trans_rename, pushPerm_pushPerm]

theorem perm_mul_odd : (perm (pushPerm IndexRelabelling.even g) * rename IndexRelabelling.odd : G.Symmetry) = rename IndexRelabelling.odd := by
  ext1
  · exact rename_trans_perm (fun _ _ => by simp; omega) g
  · rw [mul_wide, perm_wide, pushPerm_pushPerm]
    refine rename_trans_perm (fun m n => ?_) g
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' n <;> simp <;> omega

end Symmetry

variable (G φ) in
structure Generated (A : Bundle Λ') where
  old : BaseChange φ G.toBundle A
  gen : A.GeneratedBy (range old.lat)
  act : G.Symmetry → Embedding A A
  act_one : act 1 = .refl _
  act_mul : ∀ σ τ, act (σ * τ) = (act τ).trans (act σ)
  act_original : ∀ σ, old.Carries σ.map (act σ)
  t : Tensor A A A
  left : ∀ S, t.left S = (act (.rename IndexRelabelling.even)).sub S
  right : ∀ S, t.right S = (act (.rename IndexRelabelling.odd)).sub S
  lat_embed : ∀ Y Z, t.lat (old.lat Y) (old.lat Z) = old.lat (G.tensor.lat Y Z)

namespace Generated

variable {A : Bundle Λ'} (X : G.Generated φ A)

theorem act_act (σ τ S) : (X.act σ).sub ((X.act τ).sub S) = (X.act (σ * τ)).sub S := by rw [X.act_mul]; rfl

theorem act_lat (σ Y) : (X.act σ).lat (X.old.lat Y) = X.old.lat (σ.map.lat Y) := ((X.act_original σ).lat Y).symm

theorem lat_ext (u v : Tensor A A A) (left : ∀ S, u.left S = v.left S) (right : ∀ S, u.right S = v.right S)
    (base : ∀ Y Z, u.lat (X.old.lat Y) (X.old.lat Z) = v.lat (X.old.lat Y) (X.old.lat Z)) (Y Z : A.Lat) :
    u.lat Y Z = v.lat Y Z :=
  X.gen.eq (u.isLatMap_left Z) (v.isLatMap_left Z) left (forall_mem_range.2 fun Y =>
    X.gen.eq (u.isLatMap_right _) (v.isLatMap_right _) right (forall_mem_range.2 (base Y)) Z) Y

theorem natural {σ α β : G.Symmetry} (h₁ : σ * .rename IndexRelabelling.even = .rename IndexRelabelling.even * α)
    (h₂ : σ * .rename IndexRelabelling.odd = .rename IndexRelabelling.odd * β)
    (base : ∀ Y Z, σ.map.lat (G.tensor.lat Y Z) = G.tensor.lat (α.map.lat Y) (β.map.lat Z)) :
    ∀ Y Z, (X.act σ).lat (X.t.lat Y Z) = X.t.lat ((X.act α).lat Y) ((X.act β).lat Z) :=
  X.lat_ext (X.t.map (X.act σ)) (X.t.comap (X.act α) (X.act β)) (by simp [left, act_act, h₁])
    (by simp [right, act_act, h₂]) (by simp [act_lat, lat_embed, base])

theorem assoc {h : ℕ ↪ ℕ} (h₁ : (IndexRelabelling.even.trans IndexRelabelling.even).trans h = IndexRelabelling.even)
    (h₂ : (IndexRelabelling.odd.trans IndexRelabelling.even).trans h = IndexRelabelling.even.trans IndexRelabelling.odd)
    (h₃ : IndexRelabelling.odd.trans h = IndexRelabelling.odd.trans IndexRelabelling.odd) (U Y Z : A.Lat) :
    (X.act (.rename h)).lat (X.t.lat (X.t.lat U Y) Z) = X.t.lat U (X.t.lat Y Z) := by
  have l := X.t.isLatMap_left
  have r := X.t.isLatMap_right
  have m := (X.act (.rename h)).isLatMap
  refine X.gen.eq (((l Y).trans (l Z)).trans m) (l _) (fun S => ?_) (forall_mem_range.2 fun U => ?_) U
  · simp only [left, act_act, ← Symmetry.rename_trans, h₁]
  refine X.gen.eq (((r _).trans (l Z)).trans m) ((l Z).trans (r _)) (fun S => ?_) (forall_mem_range.2 fun Y => ?_) Y
  · simp only [left, right, act_act, ← Symmetry.rename_trans, h₂]
  refine X.gen.eq ((r _).trans m) ((r _).trans (r _)) (fun S => ?_) (forall_mem_range.2 fun Z => ?_) Z
  · simp only [right, act_act, ← Symmetry.rename_trans, h₃]
  simp only [lat_embed, act_lat, Symmetry.rename_map, G.lat_assoc h₁ h₂ h₃]

@[reducible] def ground : Ground Λ' where
  toBundle := A
  isNeutral := X.old.isNeutral_target
  dim_eq := X.old.dim_eq.trans G.dim_eq
  rename f := X.act (.rename f)
  rename_refl := by simp [act_one]
  rename_trans f g := by rw [Symmetry.rename_trans, act_mul]
  tensor := X.t
  left_eq := DFunLike.ext _ _ X.left
  right_eq := DFunLike.ext _ _ X.right
  lat_unit := X.gen.eq (X.t.isLatMap_left _) (Embedding.isLatMap _) X.left <| forall_mem_range.2 fun Y => by
    rw [← X.old.lat_o, lat_embed, act_lat, G.lat_unit]; rfl
  lat_natural h₁ h₂ := X.natural (by simp only [← Symmetry.rename_trans, h₁])
    (by simp only [← Symmetry.rename_trans, h₂]) (G.lat_natural h₁ h₂)
  lat_comm {h} h₁ h₂ := X.lat_ext (X.t.map (X.act (.rename h))) X.t.swap
    (by simp [left, right, act_act, ← Symmetry.rename_trans, h₁])
    (by simp [left, right, act_act, ← Symmetry.rename_trans, h₂]) (by simp [lat_embed, act_lat, G.lat_comm h₁ h₂])
  lat_assoc := X.assoc
  exists_constants n pos :=
    have ⟨c, h⟩ := G.exists_constants n pos
    ⟨X.old.sub.comp c, fun V => ⟨(X.old.val_sub _).trans (h V).1, X.old.degGE_sub (h V).2⟩⟩

@[reducible] def perms [P : G.Perms] : X.ground.Perms where
  perm g := X.act (.perm g)
  perm_one := by rw [Symmetry.perm_one, act_one]
  perm_mul g k := by rw [Symmetry.perm_mul, act_mul]
  perm_trans_rename f g := by simpa only [act_mul] using congrArg X.act (Symmetry.rename_mul_perm f g)
  perm_right g S := by simp only [right, act_act, Symmetry.perm_mul_odd]
  perm_lat g := by
    simpa only [act_one, Embedding.refl_lat] using X.natural (β := 1) (Symmetry.rename_mul_perm _ g).symm
      (by rw [Symmetry.perm_mul_odd, mul_one]) (P.perm_lat g)

def extension : G.Extension X.ground φ where
  toBaseChange := X.old
  rename f := X.act_original (.rename f)
  tensor_lat Y Z := (X.lat_embed Y Z).symm
  exists_perms _ := ⟨X.perms, fun g => X.act_original (.perm g)⟩

end Generated

end Ground

end FontaineMazurTheory
