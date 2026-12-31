import Gln.GaussianModel.RankTwo.Heights.Basic
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.GeneralSubspaceProduct
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform

namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Heights Set

theorem relImage_sub {L : Lin} (R I : L.Sub Unit) :
    (R.comap (.pull (fun _ => .inr ((), ())) - .fst : Mat (Unit ⊕ Unit × Unit) Unit)).relImage I = (R ⊔ I).left Unit := by
  ext y
  simp only [Lin.Sub.mem_relImage, Lin.Sub.mem_left, Lin.Sub.mem_comap, Lin.Sub.mem_sup, Unique.forall_iff]
  exact ⟨fun ⟨x, i, r⟩ => ⟨_, r, x, i, by ext; simp⟩, fun ⟨z, r, x, i, e⟩ => ⟨x, i, by
    refine Lin.Sub.mem_comap.2 (Eq.subst (motive := (· ∈ R)) ?_ r); ext; simpa [eq_sub_iff_add_eq] using congrFun e ()⟩⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {T Z V : Set Site} {R : E.Sub Unit} {ρ r η : ℝ}

theorem exists_general (cT : T.Countable) (cZ : Z.Countable) (cV : V.Countable) (inf : Z.Infinite) (d : Disjoint (T ∪ V) Z) (d' : Disjoint T V) (o : On (T ∪ V) R)
    (p : 0 < ρ) (q : 0 < r) (e : 0 < η) : ∃ Γ : E.Sub Unit, 𝓛.neutral Γ ∧ On (T ∪ Z) Γ ∧ rk Γ ≤ ρ * r ∧
      ∀ u (F : Space 𝓛.K 𝓛.Q.P) S, F.rank = r → Disjoint F.sites V → T ∪ Z ⊆ S → General F S (𝓛.emb u R) ρ η (𝓛.emb u Γ) := by
  obtain big | small := le_total 1 (ρ * r)
  · refine ⟨⊤, Class.top _, Class.top _, by simpa, fun u F S eq _ _ => ⟨by simp, by simpa [eq], fun {X W θ _} t _ x _ _ _ _ => ⟨X, le_rfl, .rfl, x, ?_⟩⟩⟩
    simpa [eq] using mul_nonneg (by positivity : 0 ≤ ρ * r * η * θ) (rk_nonneg W)
  obtain ⟨G, Q, cQ, dQ, n, oG, -, rank, hall⟩ := exists_hall_relative (K := 𝓛.K) (β := Unit) (ι := fun _ => Unit) (μ := fun _ => Unit) (N := (⊤ : E.Sub Unit))
    (r := ρ * r) (ε := ρ * r * η) 𝓛.neutral_isRich (fun _ _ X _ => 𝓛.const_compatibility X) (Class.top _) (Class.top _) cT (cV.union cZ) (by positivity) (by simpa) (by positivity)
    fun _ => R.comap (.pull (fun _ => .inr ((), ())) - .fst)
  obtain ⟨g, fix, into⟩ : ∃ g : Equiv.Perm Site, (∀ s ∈ T ∪ V, g s = s) ∧ g '' Q ⊆ Z := by
    obtain ⟨f, i⟩ := countable_iff_exists_injOn.1 cQ
    obtain ⟨h, k⟩ := Site.exists_extend cQ (f := fun s => inf.natEmbedding _ (f s)) fun _ a _ b h => i a b ((inf.natEmbedding _).injective (Subtype.ext h))
    have into : h '' Q ⊆ Z := image_subset_iff.2 fun s m => by simp [k s m]
    obtain ⟨g, a, b⟩ := Site.exists_glue₂ (cT.union cV) cQ 1 h (by sites) (by simpa using d.mono_right into)
    exact ⟨g, a, image_congr b ▸ into⟩
  have image : g '' (T ∪ Q) ⊆ T ∪ Z := by rw [image_union, Site.image_of_fix fun s m => fix s (.inl m)]; gcongr
  have oΓ := On.mono (On.image oG g) image
  refine ⟨perm g G, 𝓛.neutral.perm_mem g n, oΓ, by simp [rank], fun u F S eq off sub' => ⟨(𝓛.emb u).on (On.mono oΓ sub'), by simp [rank, eq], ?_⟩⟩
  intro X W θ U t l x dis w i oR
  have oR' := (𝓛.emb u).on o
  have fixed : perm g (𝓛.emb u R) = 𝓛.emb u R := On.fixed oR' fix
  have pen : IsPencil T (ball 0) X (modulo θ (𝓛.emb u R)) := { countable := cT, within := by rw [ball_smul]; within }
  obtain ⟨I, m⟩ := pen.exists_isHallMin (ρ * r)
  have : On (T ∪ U) (𝓛.emb u R) := by sites
  refine ⟨I, m.le, m.within, m.lies x (by sites), ?_⟩
  obtain ⟨X, rfl⟩ : ∃ Y, move g Y = X := ⟨move g⁻¹ X, by simp⟩
  obtain ⟨W, rfl⟩ : ∃ Y, perm g Y = W := ⟨perm g⁻¹ W, by simp⟩
  have pre : g ⁻¹' U ⊆ (T ∪ Q)ᶜ := fun s a b => disjoint_left.1 dis (sub' (image ⟨s, b, rfl⟩)) a
  replace x := Lies.mono (lies_move.1 x) pre
  replace w := On.mono (on_perm.1 w) pre
  replace l : X ≤ lat W := by simpa using (move g⁻¹).mono l
  replace i : Indep W (𝓛.emb u R) := by rw [← fixed] at i; simpa only [perm_inv_perm] using i.perm g⁻¹
  have h := hall (𝓛.emb u) () (fun _ _ _ _ a b => by simpa [𝓛.emb_neutral u a, 𝓛.emb_neutral u b] using 𝓛.red_sup a b) X (twist θ (lat W))
    ((sub (𝓛.emb u R) ⊔ twist θ (lat W)).left Unit) θ W x (by sites)
    (by simp [← relImage_sub]) t
    (by rw [Hall.product_eq_left, Lax.map_left]; gcongr; simpa using le_sup_of_le_right ((twist θ).mono l)) w (by simp only [Hom.map_comap]; sites)
    (by simpa using l.trans inf_le_left) (by simp [twist_lat])
  have pen' : IsPencil T (ball 0) X (sub (𝓛.emb u R) ⊔ twist θ (lat W)) := { countable := cT, within := by rw [ball_smul]; within }
  obtain ⟨J, k⟩ := pen'.exists_isHallMin (ρ * r)
  have same {Y} (y : Y ≤ lat W) : len Y (sub (𝓛.emb u R) ⊔ twist θ (lat W)) = len (move g Y) (modulo θ (𝓛.emb u R)) := by
    rw [show modulo θ (𝓛.emb u R) = move g (modulo θ (𝓛.emb u R)) by simp [fixed], len_move]
    exact len_congr_right (le_antisymm (inf_le_inf_left _ (sup_le_sup_left (by simp [twist_lat]) _)) (le_inf inf_le_left
      ((inf_le_inf_right _ (y.trans inf_le_left)).trans (by simpa using inf_modulo_le θ bot_le i.symm))))
  rw [(𝓛.emb u).map_top, lat_top, (𝓛.emb u).rk_eq, rank, inf_comm (ball 0), ← lat, ← hallLen, ← k.eq, Hall.len_product_unit (by rw [lat_smul (by sites [(𝓛.emb u).on oG])]; within),
    lat_smul (by sites [(𝓛.emb u).on oG])] at h
  have m := m.eq.trans_le (pen.hallLen_le _ ((move g).mono k.le) (k.within.move g)
    (lies_move.2 (Lies.mono k.off fun s a b => a (by rwa [← g.injective (fix _ (.inl b))]))))
  simp only [ball_smul, twist_zero, len_move, Lin.Sub.pow_unit] at h m
  rw [same (k.le.trans l), same (inf_le_of_left_le l)] at h
  simpa [eq] using m.trans h

end RankTwoForms.Lift.Near
