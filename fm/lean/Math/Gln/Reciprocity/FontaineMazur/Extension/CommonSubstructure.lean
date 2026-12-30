import Gln.Reciprocity.FontaineMazur.Extension.TwoFrames
import Gln.Reciprocity.FontaineMazur.Extension.GeneratedLattices
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {φ : DepthHom Λ Λ'}

theorem Ground.Frame.exists_ground (F : G.Frame φ 0) :
    ∃ (G' : Ground Λ') (e : G.Extension G' φ) (j : Embedding G'.toBundle F.P),
      (∀ f S, j.sub ((G'.rename f).sub S) = (F.act (.rename f)).sub (j.sub S)) ∧
      (∀ S, j.sub (e.sub S) = F.old.sub S) ∧ ∀ X, F.OnFirst X → F.OnSecond X → X ∈ Set.range j.sub := by
  have := F.embedLeft.toBaseChange.isNeutral_target
  have := F.embedRight₂.toBaseChange.isNeutral_target
  let L := F.t.leftEmbedding (F.embedRight₂.dim_eq.trans G.dim_eq)
  let R := F.t.rightEmbedding (F.embedLeft.dim_eq.trans G.dim_eq)
  have oldL (Y) : L.lat (F.embedLeft.lat Y) = (F.act (.rename IndexRelabelling.even)).lat (F.old.lat Y) := by
    simpa [L, ← (F.act_original _).lat, lat_unit] using F.lat_embed Y G.o
  have oldR (Y) : R.lat (F.embedRight₂.lat Y) = (F.act (.rename IndexRelabelling.odd)).lat (F.old.lat Y) := by
    simpa [R, ← (F.act_original _).lat, unit_lat] using F.lat_embed G.o Y
  let both := ((Substructure.ofRange L).comap (F.act (.rename IndexRelabelling.even))).inter
    ((Substructure.ofRange R).comap (F.act (.rename IndexRelabelling.odd)))
  let s := Substructure.all fun σ => both.comap (F.act σ)
  have old_mem (S) : F.old.sub S ∈ s.subs := fun σ =>
    ⟨⟨F.embedLeft.sub (σ.map.sub S), by simp [L, F.left_embed₂, ← (F.act_original _).sub, left_eq]⟩,
      F.embedRight₂.sub (σ.map.sub S), by simp [R, F.right_embed₂, ← (F.act_original _).sub, right_eq]⟩
  obtain ⟨A, j, subs, has, lats, gen⟩ := s.exists_generated (gens := Set.range F.old.lat)
    (Set.range_subset_iff.2 fun Y σ => ⟨⟨_, (oldL (σ.map.lat Y)).trans (by rw [(F.act_original σ).lat])⟩,
      _, (oldR (σ.map.lat Y)).trans (by rw [(F.act_original σ).lat])⟩) ⟨_, F.old.lat_o⟩
  have mem (S σ) : (F.act σ).sub (j.sub S) ∈ both.subs := subs.le ⟨S, rfl⟩ σ
  have memS (S) : j.sub S ∈ both.subs := by simpa only [F.act_one, Embedding.refl_sub] using mem S 1
  have memY (Y) : j.lat Y ∈ both.lats := by
    have : (F.act 1).lat (j.lat Y) ∈ both.lats := lats Y 1
    rwa [F.act_one] at this
  have injS := j.isometry_sub.injective
  have injY := j.isometry_lat.injective
  obtain ⟨b, bS : ∀ S, j.sub (b.sub S) = F.old.sub S, bY : ∀ Y, j.lat (b.lat Y) = F.old.lat Y⟩ :=
    j.exists_baseChange_into F.old.toBaseChange (fun S => subs.ge (old_mem S)) fun Y => has ⟨Y, rfl⟩
  replace gen : A.GeneratedBy (Set.range b.lat) := gen.mono fun _ ⟨Y, h⟩ => ⟨Y, injY ((bY Y).trans h)⟩
  have keep (σ S) : (F.act σ).sub (j.sub S) ∈ Set.range j.sub := subs.ge fun τ => by
    have := mem S (τ * σ)
    rwa [F.act_mul] at this
  choose act aS aY using fun σ => j.exists_embedding_into (j.trans (F.act σ)) (keep σ)
    (gen.mem (j.trans (F.act σ)).isLatMap (.ofRange j) (keep σ) (Set.forall_mem_range.2 fun Y =>
      ⟨b.lat (σ.map.lat Y), by simp only [Embedding.trans_lat, bY, (F.act_original σ).lat]⟩))
  obtain ⟨l, lS, lY⟩ := L.exists_embedding_into (j.trans (F.act (.rename IndexRelabelling.even))) (memS · |>.1) (memY · |>.1)
  obtain ⟨r, rS, rY⟩ := R.exists_embedding_into (j.trans (F.act (.rename IndexRelabelling.odd))) (memS · |>.2) (memY · |>.2)
  have left (S) : j.sub ((act (.rename IndexRelabelling.even)).sub S) = (F.t.comap l r).left S := (aS _ S).trans (lS S).symm
  have right (S) : j.sub ((act (.rename IndexRelabelling.odd)).sub S) = (F.t.comap l r).right S := (aS _ S).trans (rS S).symm
  have lat (Y Z) : j.lat (b.lat (G.tensor.lat Y Z)) = (F.t.comap l r).lat (b.lat Y) (b.lat Z) := by
    rw [bY, ← F.lat_embed]
    exact congrArg₂ F.t.lat (L.isometry_lat.injective (by simp only [lY, oldL, Embedding.trans_lat, bY]))
      (R.isometry_lat.injective (by simp only [rY, oldR, Embedding.trans_lat, bY]))
  obtain ⟨t, tl, tr, tY⟩ := j.exists_tensor_into (F.t.comap l r) (⟨_, left ·⟩) (⟨_, right ·⟩)
    (gen.tensor_mem gen _ (.ofRange j) (⟨_, left ·⟩) (⟨_, right ·⟩) (by
      rintro _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩; exact ⟨_, lat Y Z⟩))
  let X : G.Generated φ A :=
    { old := b, gen, act, t
      act_one := by ext; exacts [injS (by simp [aS, F.act_one]), injY (by simp [aY, F.act_one])]
      act_mul := fun _ _ => by ext; exacts [injS (by simp [aS, F.act_mul]), injY (by simp [aY, F.act_mul])]
      act_original := fun σ => ⟨fun _ => injS (by simp [aS, bS, (F.act_original σ).sub]),
        fun _ => injY (by simp [aY, bY, (F.act_original σ).lat])⟩
      left := fun S => injS (by rw [tl, left])
      right := fun S => injS (by rw [tr, right])
      lat_embed := fun Y Z => injY (by rw [tY, lat]) }
  exact ⟨X.ground, X.extension, j, fun _ => aS _, bS, fun _ h k => subs.ge fun σ => ⟨h σ, k σ⟩⟩

end FontaineMazurTheory
