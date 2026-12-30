import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.Basic
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.PresentationProduct
import Gln.Reciprocity.FontaineMazur.Extension.Substructure
import Gln.Reciprocity.FontaineMazur.Extension.Scalars

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open Bundle IndexRelabelling Move

variable {Λ : DepthSpace} {G : Ground Λ}

namespace Descent

variable {f g h : ℕ ↪ ℕ}

theorem reassoc (e : f.trans g = h) (k : ℕ ↪ ℕ) : f.trans (g.trans k) = h.trans k := e ▸ rfl

@[local simp] theorem even_both (f g k : ℕ ↪ ℕ) : even.trans ((both f g).trans k) = f.trans (even.trans k) :=
  reassoc (even_trans_both f g) k

@[local simp] theorem odd_both (f g k : ℕ ↪ ℕ) : odd.trans ((both f g).trans k) = g.trans (odd.trans k) :=
  reassoc (odd_trans_both f g) k

@[local simp] theorem even_join (ne) (k : ℕ ↪ ℕ) : even.trans ((join f g ne).trans k) = f.trans k := reassoc (even_trans_join ..) k

@[local simp] theorem odd_join (ne) (k : ℕ ↪ ℕ) : odd.trans ((join f g ne).trans k) = g.trans k := reassoc (odd_trans_join ..) k

attribute [local simp] Move.trans_assoc both_trans both_refl Ground.rename_rename_sub Ground.rename_rename_lat

theorem fixed_of_two {α : Type} (a : (ℕ ↪ ℕ) → α → α) (inj : ∀ f, (a f).Injective)
    (comp : ∀ f g x, a g (a f x) = a (f.trans g) x) {x : α} (fixed : ∀ b, a (both b b) x = x) (f) : a f x = x := by
  have base : a even x = a odd x := inj (join _ _ both_ne_both) (by simp only [comp, even_trans_join, odd_trans_join, fixed])
  have := congrArg (a (both f (.refl ℕ))) base
  simp only [comp, even_trans_both, odd_trans_both, natEmbedding_refl_trans] at this
  exact inj even (by rw [comp, this, base])

variable (G) in
def onEven : Substructure G.toBundle where
  subs := {S | ∀ h, (hide G h).sub S = S}
  lats := {Y | ∀ h, (hide G h).lat Y = Y}
  bot_mem _ := map_bot _
  top_mem _ := map_top _
  sup_mem a b h := by rw [map_sup, a h, b h]
  inf_mem a b h := by rw [map_inf, a h, b h]
  isClosed := Set.setOf_forall _ ▸ isClosed_iInter fun h => isClosed_eq (hide G h).continuous_sub continuous_id
  o_mem _ := Embedding.lat_o _
  latClosed := ⟨fun a b h => by rw [map_sup, a h, b h], fun a b h => by rw [map_inf, a h, b h],
    fun δ _ a h => by rw [Embedding.lat_vadd, a h], fun c a b h => by rw [Embedding.lat_cut, a h, b h, c h],
    Set.setOf_forall _ ▸ isClosed_iInter fun h => isClosed_eq (hide G h).continuous_lat continuous_id⟩
  lattice_harderNarasimhanStep_mem {Y _ _} y a b le t h := by
    rw [← (hide G h).harderNarasimhanStep_sub Y.deg le]
    simp only [y h, a h, b h]

variable {S : G.Sub} {Y Z : G.Lat}

theorem both_sub (mem : S ∈ (onEven G).subs) (f g) : (G.rename (both f g)).sub S = (G.rename (both f (.refl ℕ))).sub S := by
  conv_rhs => rw [← mem g]
  simp

theorem both_lat (mem : Y ∈ (onEven G).lats) (f g) : (G.rename (both f g)).lat Y = (G.rename (both f (.refl ℕ))).lat Y := by
  conv_rhs => rw [← mem g]
  simp

theorem sub_mem (mem : S ∈ (onEven G).subs) (f g) : (G.rename (both f g)).sub S ∈ (onEven G).subs := fun h => by
  simp [both_sub mem f g, both_sub mem f h]

theorem lat_mem (mem : Y ∈ (onEven G).lats) (f g) : (G.rename (both f g)).lat Y ∈ (onEven G).lats := fun h => by
  simp [both_lat mem f g, both_lat mem f h]

theorem shuffle_lat (Y Z : G.Lat) : (shuffle G).lat Y Z = (G.rename (join _ _ both_ne_both)).lat (G.tensor.lat Y Z) := rfl

theorem lat_rename (f g) (Y Z : G.Lat) :
    G.tensor.lat ((G.rename f).lat Y) ((G.rename g).lat Z) = (G.rename (both f g)).lat (G.tensor.lat Y Z) :=
  (G.lat_natural (even_trans_both f g) (odd_trans_both f g) Y Z).symm

theorem shuffle_natural (l : even.trans h = f.trans even) (r : odd.trans h = g.trans odd) (b) (Y Z : G.Lat) :
    (G.rename (both h (both b b))).lat ((shuffle G).lat Y Z) =
      (shuffle G).lat ((G.rename (both f b)).lat Y) ((G.rename (both g b)).lat Z) := by
  simp only [shuffle_lat, lat_rename, G.rename_rename_lat]
  congr 3
  refine natEmbedding_ext_even_odd ?_ ?_ <;> simp [l, r]

theorem shuffle_mem (hY : Y ∈ (onEven G).lats) (hZ : Z ∈ (onEven G).lats) : (shuffle G).lat Y Z ∈ (onEven G).lats :=
  fixed_of_two (fun h => (hide G h).lat) (fun _ => (Embedding.isometry_lat _).injective) (by simp) fun b => by
    rw [shuffle_natural (f := .refl ℕ) (g := .refl ℕ) rfl rfl, hY b, hZ b]

theorem shuffle_comm (l : even.trans h = odd) (r : odd.trans h = even) (Y Z : G.Lat) :
    (G.rename (both h h)).lat ((shuffle G).lat Y Z) = (shuffle G).lat Z Y := by
  simp only [shuffle_lat, ← G.lat_comm l r Y Z, G.rename_rename_lat]
  congr 3
  refine natEmbedding_ext_even_odd ?_ ?_ <;> simp [l, r, reassoc l, reassoc r]

theorem shuffle_assoc (l : (even.trans even).trans h = even) (m : (odd.trans even).trans h = even.trans odd)
    (r : odd.trans h = odd.trans odd) (X Y Z : G.Lat) :
    (G.rename (both h h)).lat ((shuffle G).lat ((shuffle G).lat X Y) Z) = (shuffle G).lat X ((shuffle G).lat Y Z) := by
  have first := fun f => lat_rename (G := G) f (.refl ℕ)
  have second := lat_rename (G := G) (.refl ℕ)
  simp only [G.rename_refl, Embedding.refl_lat] at first second
  simp only [shuffle_lat, first, second, ← G.lat_assoc l m r, G.rename_rename_lat]
  have l' := reassoc l
  have m' := reassoc m
  simp only [Move.trans_assoc] at l m l' m'
  congr 3
  refine natEmbedding_ext_even_odd (natEmbedding_ext_even_odd ?_ ?_) ?_ <;> simp [l, m, r, l', m', reassoc r]

theorem shuffle_even (Y Z : G.Lat) :
    (shuffle G).lat ((G.rename even).lat Y) ((G.rename even).lat Z) = (G.rename even).lat (G.tensor.lat Y Z) := by
  simp only [shuffle_lat, lat_rename, G.rename_rename_lat]
  congr 3
  refine natEmbedding_ext_even_odd ?_ ?_ <;> simp

theorem exists_descent (mem : S ∈ (onEven G).subs) (fixed : ∀ b, (G.rename (both (both (.refl ℕ) b) (.refl ℕ))).sub S = S) :
    ∃ j, (G.rename j).sub S ∈ (onEven G).subs ∧ (G.rename (both even (.refl ℕ))).sub ((G.rename j).sub S) = S := by
  obtain ⟨j, l, r⟩ : ∃ j : ℕ ↪ ℕ, even.trans j = both (.refl ℕ) even ∧ odd.trans j = odd.trans odd :=
    ⟨join _ _ fun m n => by simp only [both_apply, Function.Embedding.trans_apply, even_apply, odd_apply]; split_ifs <;> omega,
      even_trans_join .., odd_trans_join ..⟩
  have moved : (G.rename j).sub S ∈ (onEven G).subs :=
    fixed_of_two (fun h => (hide G h).sub) (fun _ => (Embedding.isometry_sub _).injective) (by simp) fun b => by
      conv_rhs => rw [← fixed b, ← both_sub mem _ b]
      simp only [G.rename_rename_sub]
      congr 3
      refine natEmbedding_ext_even_odd ?_ ?_ <;> simp [l, r, reassoc l, reassoc r]
  refine ⟨j, moved, (G.rename j).isometry_sub.injective (Eq.trans ?_ (moved odd))⟩
  rw [G.rename_rename_sub _ j, show (both even (.refl ℕ)).trans j = both (.refl ℕ) odd by refine natEmbedding_ext_even_odd ?_ ?_ <;> simp [l, r]]

theorem rename_perm_lat (P : G.Perms) (f g) (Y : G.Lat) :
    (G.rename f).lat ((P.perm g).lat Y) = (P.perm (pushPerm f g)).lat ((G.rename f).lat Y) :=
  congrArg (·.lat Y) (P.perm_trans_rename f g)

theorem exists_extension (G : Ground Λ) [split : G.SplitPlaces] :
    ∃ (G' : Ground Λ) (_ : G.Extension G' (.id Λ)), G'.SplitPlaces ∧ Descends G' := by
  obtain ⟨A, i, subs, lats, fin⟩ : ∃ (A : Bundle Λ) (i : Embedding A G.toBundle), Set.range i.sub = (onEven G).subs ∧
      Set.range i.lat = (onEven G).lats ∧ ∀ S, (i.sub S).FinDeg → S.FinDeg :=
    ⟨_, _, (onEven G).range_incl_sub, (onEven G).range_incl_lat, fun _ h => h⟩
  have mS S : i.sub S ∈ (onEven G).subs := subs.le ⟨S, rfl⟩
  have mY Y : i.lat Y ∈ (onEven G).lats := lats.le ⟨Y, rfl⟩
  have iS := i.isometry_sub.injective
  have iY := i.isometry_lat.injective
  have ext {a b : Embedding A A} (hS : ∀ S, i.sub (a.sub S) = i.sub (b.sub S)) (hY : ∀ Y, i.lat (a.lat Y) = i.lat (b.lat Y)) : a = b :=
    Embedding.ext (DFunLike.ext _ _ fun S => iS (hS S)) (DFunLike.ext _ _ fun Y => iY (hY Y))
  choose r rS rY using fun f => i.exists_embedding_into (i.trans (G.rename (both f (.refl ℕ))))
    (fun S => subs.ge (sub_mem (mS S) _ _)) fun Y => lats.ge (lat_mem (mY Y) _ _)
  obtain ⟨t, tl, tr, tY⟩ := i.exists_tensor_into ((shuffle G).comap i i)
    (fun S => subs.ge (by simpa [shuffle] using sub_mem (mS S) even even))
    (fun S => subs.ge (by simpa [shuffle] using sub_mem (mS S) odd odd)) fun Y Z => lats.ge (shuffle_mem (mY Y) (mY Z))
  obtain ⟨e, eS, eY⟩ := i.exists_embedding_into (G.rename even) (fun S => subs.ge fun h => by simp) fun Y => lats.ge fun h => by simp
  simp only [Embedding.trans_sub, Embedding.trans_lat, Tensor.comap_lat] at rS rY tY
  replace tl S : t.left S = (r even).sub S := iS (by simp [tl, rS, shuffle, both_sub (mS S) even even])
  let G' : Ground Λ :=
    { toBundle := A
      isNeutral := i.isNeutral_source
      dim_eq := i.dim_eq.symm.trans G.dim_eq
      rename := r
      rename_refl := ext (by simp [rS]) (by simp [rY])
      rename_trans f g := ext (by simp [rS]) (by simp [rY])
      tensor := t
      left_eq := DFunLike.ext _ _ tl
      right_eq := DFunLike.ext _ _ fun S => iS (by simp [tr, rS, shuffle, both_sub (mS S) odd odd])
      lat_unit Y := iY (by simp [tY, rY, shuffle, both_lat (mY Y) even even])
      lat_natural a b Y Z := iY (by simp only [rY, tY, ← shuffle_natural a b, both_refl])
      lat_comm {h} a b Y Z := iY (by rw [rY, ← both_lat (mY _) h h, tY, tY, shuffle_comm a b])
      lat_assoc {h} a b c X Y Z := iY (by rw [rY, ← both_lat (mY _) h h]; simp only [tY, shuffle_assoc a b c])
      exists_constants n pos :=
        let ⟨c, h⟩ := G.exists_constants n pos
        ⟨e.sub.comp c, fun V => ⟨(e.val_sub _).trans (h V).1, e.degGE_sub (h V).2⟩⟩ }
  refine ⟨G', ⟨⟨⟨e.sub, e.lat, e.val_sub, e.val_lat, e.lat_o, e.lat_vadd, e.lat_cut, e.finDeg_sub, e.deg_sub⟩, e.lat_slopesLE⟩,
    fun f => ⟨fun S => iS ?_, fun Y => iY ?_⟩, fun Y Z => iY ?_, fun P => ?_⟩, ⟨fun {Y} fixed => ?_⟩, fun {S} fixed => ?_⟩
  · simp [G', rS, eS]
  · simp [G', rY, eY]
  · simp [G', tY, eY, shuffle_even]
  · choose p pS pY using fun g => i.exists_embedding_into (i.trans (P.perm (pushPerm even g)))
      (fun S => subs.ge fun h => by simp [rename_perm, pushPerm_pushPerm, mS S h])
      fun Y => lats.ge fun h => by simp [rename_perm_lat, pushPerm_pushPerm, mY Y h]
    refine ⟨⟨p, ext ?_ ?_, fun g k => ext ?_ ?_, fun f g => ext ?_ ?_, fun g S => iS ?_, fun g Y Z => iY ?_⟩,
      fun g => ⟨fun S => iS ((eS _).trans (Eq.trans ?_ (pS ..).symm)), fun Y => iY ((eY _).trans (Eq.trans ?_ (pY ..).symm))⟩⟩
    · simp [G', pS, P.perm_one]
    · simp [G', pY, P.perm_one]
    · simp [G', pS, P.perm_mul]
    · simp [G', pY, P.perm_mul]
    · simp [G', pS, rS, rename_perm, pushPerm_pushPerm]
    · simp [G', pY, rY, rename_perm_lat, pushPerm_pushPerm]
    · simpa [G', pS, tr, shuffle, G.right_eq, rename_perm, pushPerm_pushPerm] using
        congrArg (G.rename (join _ _ both_ne_both)).sub (P.perm_right (pushPerm even g) (i.sub S))
    · simp [G', pY, tY, shuffle_lat, ← P.perm_lat, rename_perm_lat, pushPerm_pushPerm]
    · simp [G', eS, rename_perm]
    · simp [G', eY, rename_perm_lat]
  · obtain ⟨δ, eq⟩ := split.exists_eq_vadd (Y := i.lat Y) <| fixed_of_two (fun f => (G.rename f).lat)
      (fun _ => (Embedding.isometry_lat _).injective) G.rename_rename_lat fun b => by
        rw [both_lat (mY Y), ← rY]; exact congrArg _ (fixed b)
    exact ⟨δ, iY (eq.trans (by simp [G']))⟩
  · obtain ⟨j, mem, eq⟩ := exists_descent (mS S) fun b => (rS ..).symm.trans (congrArg _ (fixed _ (even_trans_both ..)))
    obtain ⟨S', h⟩ := subs.ge mem
    exact ⟨S', (tl S').trans (iS (by rw [rS, h, eq])), fun f => fin _ (h ▸ (G.rename j).finDeg_sub (i.finDeg_sub f))⟩

end Descent

theorem exists_descends (G : Ground Λ) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (_ : G.Extension G' φ), G'.SplitPlaces ∧ Descends G' := by
  obtain ⟨Λ', G₁, φ, e, split, -⟩ := G.exists_extension_splitPlaces
  obtain ⟨G₂, e', h⟩ := Descent.exists_extension G₁
  exact ⟨Λ', G₂, _, e.trans e', h⟩

end FontaineMazurTheory.Local.NewPlaces
