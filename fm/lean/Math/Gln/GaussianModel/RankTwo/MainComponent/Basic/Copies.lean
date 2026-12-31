import Gln.GaussianModel.RankTwo.MainComponent.Basic.Proportions

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N N' V : Fam K P I} {m : Level} {a b c k : ℝ} {S T : I → Set Site}
  {g : I → Equiv.Perm Site} {E : I → K.Sub Unit}

namespace Fam

@[simp] theorem mul_source (i) : (N * V).source i = N.source i ⊓ V.source i := rfl
@[simp] theorem mul_kernel (i) : (N * V).kernel i = fun z => N.kernel i z ⊔ V.kernel i z := rfl
@[simp] theorem times_source (i) : (N.times E).source i = N.source i ⊓ E i := rfl
@[simp] theorem times_kernel : (N.times E).kernel = N.kernel := rfl

variable (P) in
def constantFactorSystem (E : I → K.Sub Unit) : Fam K P I := ⟨E, fun _ _ => ⊥⟩

theorem times_eq_mul : N.times E = N * constantFactorSystem P E := by change mk .. = mk ..; simp [constantFactorSystem]

protected theorem mul_comm (N V : Fam K P I) : N * V = V * N := by change mk .. = mk ..; simp [inf_comm, sup_comm]
protected theorem mul_assoc (N V W : Fam K P I) : N * V * W = N * (V * W) := by change mk .. = mk ..; simp [inf_assoc, sup_assoc]

instance : CommSemigroup (Fam K P I) := { mul_assoc := Fam.mul_assoc, mul_comm := Fam.mul_comm }

protected theorem IsSupportedOn.mono (o : N.IsSupportedOn S) (h : S ≤ T) : N.IsSupportedOn T := ⟨fun i => GaussianFoundations.On.mono (o.source i) (h i), fun i z => GaussianFoundations.On.mono (o.kernel i z) (h i)⟩

protected theorem IsSupportedOn.mul (o : N.IsSupportedOn S) (v : V.IsSupportedOn S) : (N * V).IsSupportedOn S :=
  ⟨fun i => Class.inf _ (o.source i) (v.source i), fun i z => Class.sup _ (o.kernel i z) (v.kernel i z)⟩

theorem on_constantFactorSystem (h : ∀ i, GaussianFoundations.On (S i) (E i)) : (constantFactorSystem P E).IsSupportedOn S := ⟨h, fun _ _ => Class.bot _⟩

protected theorem IsSupportedOn.times (o : N.IsSupportedOn S) (h : ∀ i, GaussianFoundations.On (S i) (E i)) : (N.times E).IsSupportedOn S := ⟨fun i => Class.inf _ (o.source i) (h i), o.kernel⟩

theorem IsSupportedOn.familySample_mul (o : N.IsSupportedOn S) (v : V.IsSupportedOn Sᶜ) : (N * V).familySample = N.familySample * V.familySample :=
  funext fun i => (RankTwoForms.sampledSystem_mul (o.source i) (o.kernel i) (v.source i) (v.kernel i)).symm

theorem exists_fresh (X : I → Samp K P) (c : ∀ i, (S i).Countable) : ∃ (V : Fam K P I) (T : I → Set Site), (∀ i, (T i).Countable) ∧ T ≤ Sᶜ ∧ V.IsSupportedOn T ∧
    (∀ i z, V.kernel i z ≤ V.source i) ∧ V.familySample = X := by
  choose N A T t d n a l e using fun i => (X i).exists_off (c i)
  have := fun i => HasLim.of_on (t i) (a i)
  exact ⟨⟨N, A⟩, T, t, fun i => (d i).subset_compl_left, ⟨n, a⟩, l, funext e⟩

theorem exists_off (X : I → Samp K P) (c : ∀ i, (S i).Countable) : ∃ V : Fam K P I, V.IsSupportedOn Sᶜ ∧ V.familySample = X :=
  (exists_fresh X c).imp fun _ ⟨_, _, l, o, _, e⟩ => ⟨o.mono l, e⟩

variable (g N N') in
structure IsCopy : Prop where
  source (i) : perm (g i) (N.source i) = N'.source i
  ker (i z) : perm (g i) (N.ker i z) = N'.ker i z

theorem sample_eq_iff : N.familySample = N'.familySample ↔ ∃ g, N.IsCopy N' g := by
  refine ⟨fun h => ?_, fun ⟨g, h⟩ => funext fun i => RankTwoForms.sample_eq_iff.2 ⟨g i, h.source i, h.ker i⟩⟩
  choose g a b using fun i => RankTwoForms.sample_eq_iff.1 (congrFun h i)
  exact ⟨g, a, b⟩

variable (N g) in
def copy : Fam K P I := ⟨fun i => perm (g i) (N.source i), fun i z => perm (g i) (N.kernel i z)⟩

variable (N g) in
theorem isCopy : N.IsCopy (N.copy g) g := ⟨fun _ => rfl, fun _ _ => Hom.map_inf ..⟩

variable {𝓢 : Surface K P} {Y J : I → K.Mod Unit}

theorem exists_on (N : Fam K P I) (Y : I → K.Mod Unit) : ∃ S : I → Set Site, (∀ i, (S i).Countable) ∧ N.IsSupportedOn S ∧ ∀ i, Lies (S i) (Y i) := by
  choose S s n a using fun i => exists_common_sites (N.source i) (N.kernel i)
  choose T t y using fun i => exists_lies (Y i)
  exact ⟨S ⊔ T, fun i => (s i).union (t i), IsSupportedOn.mono ⟨n, a⟩ le_sup_left, fun i => Lies.inr (y i)⟩

theorem IsSupportedOn.lies (o : N.IsSupportedOn S) (i) : Lies (S i) (N.lat i) := lies_lat.2 (o.source i)

theorem lenShare_ker {i} {Y : K.Mod Unit} (l : Y ≲ N.lat i) (v : Weight P) (f) :
    v.lenShare (vanish (N.lat i) (N.ker i) f) Y = v.lenShare (vanish (N.lat i) (N.kernel i) f) Y :=
  v.lenShare_vanish_inf (within_sub_iff.1 (l.trans_le (N.lat_le_sub i))) (N.lat_le_sub i) _ f

namespace IsCopy
variable (h : N.IsCopy N' g)
include h

theorem symm : N'.IsCopy N g⁻¹ := ⟨fun i => by simp [← h.source], fun i z => by simp [← h.ker]⟩

theorem sample_eq : N'.familySample = N.familySample := (sample_eq_iff.2 ⟨g, h⟩).symm

theorem lat_eq (i) : move (g i) (N.lat i) = N'.lat i := by simp [Fam.lat, h.source]

theorem le_lat (l : Y ≤ N.lat) : (fun i => move (g i) (Y i)) ≤ N'.lat := fun i => h.lat_eq i ▸ move_le_move_iff.2 (l i)

theorem shareOn_eq (l : Y ≤ N.lat) (v f) : 𝓢.shareOn 𝒰 N' (fun i => move (g i) (Y i)) v f = 𝓢.shareOn 𝒰 N Y v f := by
  unfold Surface.shareOn; congr 1; ext i
  rw [h.sample_eq, ← lenShare_ker (h.le_lat l i).within, ← lenShare_ker (l i).within, ← v.lenShare_move (g i) _ (Y i)]
  simp only [move_vanish, h.lat_eq, h.ker]

theorem share_eq (l : Y ≤ N.lat) (m) : 𝓢.share 𝒰 N' (fun i => move (g i) (Y i)) m = 𝓢.share 𝒰 N Y m := h.shareOn_eq l ..

theorem gaussShare_eq (l : Y ≤ N.lat) (k) : 𝓢.gaussShare 𝒰 N' (fun i => move (g i) (Y i)) k = 𝓢.gaussShare 𝒰 N Y k := h.shareOn_eq l ..

theorem has (y : 𝓢.Has 𝒰 N Y m k) : 𝓢.Has 𝒰 N' (fun i => move (g i) (Y i)) m k :=
  ⟨h.le_lat y.le, (h.share_eq y.le m).trans y.points, (h.gaussShare_eq y.le k).trans y.gauss⟩

theorem lengthLe_iff : 𝓢.LengthLe 𝒰 κ N' (fun i => move (g i) (Y i)) (fun i => move (g i) (J i)) c ↔ 𝓢.LengthLe 𝒰 κ N Y J c := by
  simp only [Surface.LengthLe, move_within_iff, len_move, h.sample_eq]

theorem dim_eq (Y : I → K.Mod Unit) (m k) : 𝓢.dim 𝒰 κ N' (fun i => move (g i) (Y i)) m k = 𝓢.dim 𝒰 κ N Y m k :=
  congrArg sInf <| Set.ext fun _ => ⟨fun ⟨_, j, n⟩ => ⟨_, h.symm.has j, by simpa using h.symm.lengthLe_iff.2 n⟩, fun ⟨_, j, n⟩ => ⟨_, h.has j, h.lengthLe_iff.2 n⟩⟩

end IsCopy

theorem dim_lat_congr (h : N.familySample = N'.familySample) (m k) : 𝓢.dim 𝒰 κ N N.lat m k = 𝓢.dim 𝒰 κ N' N'.lat m k := by
  obtain ⟨g, h⟩ := sample_eq_iff.1 h
  simp only [← h.dim_eq, h.lat_eq]

end Fam

namespace Surface.IsFrame
variable {𝓢 : Surface K P} (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (o : N.IsSupportedOn S) (s : ∀ i, (S i).Countable) (p : 0 < c)
include h o s p

theorem exists_block : ∃ V : Fam K P I, V.IsSupportedOn Sᶜ ∧ 𝓢.Rect 𝒰 V.familySample c 0 ∧ 𝓢.IsFrame 𝒰 (N * V).familySample κ (a + c) b := by
  obtain ⟨X, h⟩ := h.exists_fst p
  obtain ⟨V, v, rfl⟩ := Fam.exists_off X s
  exact ⟨V, v, o.familySample_mul v ▸ h⟩

theorem exists_mirror : ∃ V : Fam K P I, V.IsSupportedOn Sᶜ ∧ 𝓢.Rect 𝒰 V.familySample 0 c ∧ 𝓢.IsFrame 𝒰 (N * V).familySample κ a (b + c) := by
  obtain ⟨X, h⟩ := h.exists_snd p
  obtain ⟨V, v, rfl⟩ := Fam.exists_off X s
  exact ⟨V, v, o.familySample_mul v ▸ h⟩

end Surface.IsFrame
end RankTwoForms.Component
