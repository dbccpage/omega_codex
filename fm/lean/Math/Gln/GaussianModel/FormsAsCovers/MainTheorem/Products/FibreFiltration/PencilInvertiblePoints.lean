import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreLengths

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Steps

theorem isUnit_of_central {K : Type} [OpField K] {x : K} (h : ∀ y, y * x = x * y) (ne : x ≠ 0) : IsUnit x := by
  obtain ⟨y, e⟩ := OpField.regular x
  have fix (g : 𝔖) : g • x = x := by
    obtain ⟨θ, u, -, k⟩ := OpField.swaps g ∅ (fun _ => x) Set.countable_empty nofun
    exact u.mul_left_injective ((k 0).symm.trans (h θ))
  have same : ev x = od x := ((exists_move_eq TestsBoundedBy.even x).elim fun g e => e.trans (fix g)).trans ((exists_move_eq TestsBoundedBy.odd x).elim fun g e => (e.trans (fix g)).symm)
  have : ‖ev x * od (y * x - 1)‖ = 0 := by rw [same, ← map_mul, mul_sub, ← mul_assoc, e]; simp
  have : y * x = 1 := by
    rw [show ‖ev x * od (y * x - 1)‖ = ‖x‖ * ‖y * x - 1‖ from (OpField.tensor (evenEmbedding_apart_oddEmbedding ..)).2.trans (by simp [-map_sub])] at this; simpa [ne, sub_eq_zero] using this
  exact ⟨⟨x, y, (h y).symm.trans this, this⟩, rfl⟩

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (F : Frame ι X H)

theorem exists_leg {f : ℚ≥0} (pos : 0 < f) : ∃ L : Leg ι, L.f = f ∧ ∀ (W : Stage F) j n, IsUnit ((L.point W j).1 n).1 := by
  let v n j := F.fast.monomial n (Pi.single j f)
  have some n : ∃ s : ℕ, ∀ j ≥ s, v n 1 ≠ j • v n 0 := by
    by_contra! h
    obtain ⟨i, -, a⟩ := h 0; obtain ⟨j, l, b⟩ := h (i + 1)
    have : (i : ℚ) = j := ((emb X.k X.F).toRingHom.comp (algebraMap ℚ X.k)).injective (by
      rw [a, nsmul_eq_mul, nsmul_eq_mul] at b; rw [map_natCast, map_natCast]; exact (AddChar.val_isUnit ..).mul_left_injective b)
    norm_cast at this; omega
  choose skip ne using some
  refine ⟨⟨f, pos, skip⟩, rfl, fun W j n => Pi.isUnit_iff.2 fun k =>
    isUnit_of_central (fun y => congrFun (Subring.mem_center_iff.1 ((Leg.point W ⟨f, pos, skip⟩ j).1 n).2 fun _ => y) k) ?_⟩
  change UltraPower.diag late ((W.Y n).change.hom (v n 1)) - (skip n + j) • UltraPower.diag late ((W.Y n).change.hom (v n 0)) ≠ 0
  rw [← map_nsmul, ← map_nsmul, ← map_sub, ← map_sub, ← norm_ne_zero_iff, norm_map, norm_map, norm_ne_zero_iff]
  exact sub_ne_zero.2 (ne n _ le_self_add)

variable {F}

theorem Leg.exists_extends (L : Leg ι) {W : Stage F} (Ker : W.Sub) (top : Point) : ∃ rel ≤ Ker, L.Extends Ker rel top := by
  let rel : W.Sub := ⨆ c : ∀ n, {c : Deg H // IsConvex (F.deg top n - c).1}, fun n => GradedSubmodules.gen ((Ker n).1 (c n))
  have row n a {V} (h : ∀ c, IsConvex (F.deg top n - c).1 → ∀ s ∈ (W.Y n).all.deg H (a - c), ∀ v ∈ (Ker n).1 c, (W.M n).act c a s v ∈ V) : (rel n).1 a ≤ V :=
    (Stage.Sub.iSup_apply ..).trans_le (iSup_le fun c => iSup₂_le fun s m => Submodule.map_le_iff_le_comap.2 (h _ (c n).2 s m))
  refine ⟨rel, fun n a => row n a fun _ _ s _ _ m => GradedSubmodules.act_mem _ m a s, fun {n a} _ l v m => ?_, fun {n a} k l => row n _ fun c low s mem v m => ?_⟩
  · classical
    refine (Stage.Sub.iSup_apply ..).ge (Submodule.mem_iSup_of_mem (Function.update (fun n => ⟨0, by simpa using F.convex_deg top n⟩) n ⟨a, l⟩) ?_)
    beta_reduce; rw [Function.update_self]
    exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by simpa using SetLike.one_mem_graded _) ⟨v, m, by simp⟩)
  set f := F.deg (Dir.fast.by L.f) n with hf
  have convex : IsConvex (a - c - f).1 := conv (Divisors.add_mem l low) (by simp only [F.deg_add, hf, Submodule.coe_sub, Submodule.coe_add]; abel)
  have onto (k : ℕ) (s : (W.Y n).all.deg H (a + k • f - c)) : s.1 ∈ AddSubmonoid.closure {s | ∃ i ≤ k, ∃ t ∈ (W.Y n).all.deg H (a - c), (L.x W n ^ (k - i) * L.y W n ^ i).1 * t = s} := by
    induction k with
    | zero => exact AddSubmonoid.subset_closure ⟨0, le_rfl, s, by simpa using s.2, by simp⟩
    | succ k ih =>
      obtain ⟨_, hp, _, hq, e⟩ := (L.isSteady_of W n (fun _ c => ((W.Y n).all.rich H).good c) convex).steady.onto (n := k)
        ((mem_whole (b := a + (k + 1) • f - c) (by module)).2 ⟨s, trivial, rfl⟩)
      obtain ⟨p, -, rfl⟩ := (mem_whole (b := a + k • f - c) (by module)).1 hp
      obtain ⟨q, -, rfl⟩ := (mem_whole (b := a + k • f - c) (by module)).1 hq
      have deg : a + k • f - c + f = a + (k + 1) • f - c := by module
      rw [← center_of (L.x_mem W n) deg, ← center_of (L.y_mem W n) deg, ← map_add] at e
      have act {x} (m : x ∈ (W.Y n).all.deg H f) p : ((selfMod ((W.Y n).all.deg H)).act (a + k • f - c) (a + (k + 1) • f - c) x p).1 = x * p.1 :=
        selfMod_act (by rwa [← deg, add_sub_cancel_left]) p
      have step {S : Set ((W.Y n).all.Alg H)} {T : AddSubmonoid _} {x y} (h : ∀ s ∈ S, x * s ∈ T) (m : y ∈ AddSubmonoid.closure S) : x * y ∈ T :=
        (AddSubmonoid.closure_le (S := T.comap (AddMonoidHom.mulLeft x))).2 h m
      rw [← Whole.of_injective e]
      refine add_mem (act (L.x_mem W n) p ▸ step ?_ (ih p))
        (act (L.y_mem W n) q ▸ step ?_ (ih q)) <;> rintro _ ⟨i, l, t, m, rfl⟩
      · exact AddSubmonoid.subset_closure ⟨i, by omega, t, m, by rw [Nat.sub_add_comm l, pow_succ', mul_assoc]; exact mul_assoc ..⟩
      · exact AddSubmonoid.subset_closure ⟨i + 1, by omega, t, m, by rw [Nat.add_sub_add_right, pow_succ', mul_left_comm]; exact mul_assoc ..⟩
  refine AddSubmonoid.closure_induction (motive := fun s _ => (W.M n).act c _ s v ∈ _) ?_ (by simp) (fun _ _ _ _ p q => by simpa using add_mem p q) (onto k ⟨s, mem⟩)
  rintro _ ⟨i, l, t, h, rfl⟩
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem l ⟨_, GradedSubmodules.act_mem _ m a t, congr($((W.M n).act_mul _ _ h (sub_add_cancel ..)) v).symm⟩)

end FormsAsCovers.Summit.Products.Lat
