import AppNav from "@/components/AppNav";
import Reviewer from "@/components/Reviewer";

export default function ReviewPage() {
  return (
    <>
      <AppNav current="/app/review" />
      <section className="mx-auto max-w-4xl px-4 py-12">
        <Reviewer />
      </section>
    </>
  );
}
